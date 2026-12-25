/* All 3-uniform hypergraphs on N points with >= M triples and at most s-1 triples inside every k points, up to isomorphism,
   by adding a point of minimum degree. usage: gen k s N M */
typedef unsigned long long U;typedef unsigned u32;
int printf(const char*,...);void*malloc(__SIZE_TYPE__);void*calloc(__SIZE_TYPE__,__SIZE_TYPE__);void*realloc(void*,__SIZE_TYPE__);void free(void*);int atoi(const char*);void exit(int);int fflush(void*);int memcmp(const void*,const void*,__SIZE_TYPE__);
#define W 13
#define MX 18
typedef struct{U w[W];}G;
static int id[MX][MX][MX],tr[816][3];static int K,S;
#define HAS(g,i) ((g)->w[(i)>>6]>>((i)&63)&1)
static void init(void){int c=0;for(int z=2;z<MX;z++)for(int y=1;y<z;y++)for(int x=0;x<y;x++){tr[c][0]=x;tr[c][1]=y;tr[c][2]=z;id[x][y][z]=id[x][z][y]=id[y][x][z]=id[y][z][x]=id[z][x][y]=id[z][y][x]=c;c++;}}
static int popc(const G*g){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(g->w[i]);return c;}
/* ---- canonical form: colour refinement + individualisation, smallest leaf */
static int cn,ce,el[816][3];static G best;static int hb;static long leaves;
static U mix(U x){x^=x>>31;x*=0x7fb5d329728ea185ULL;x^=x>>27;x*=0x81dadef4bc2dd44dULL;return x^x>>33;}
static int refine(int*c){int k=0;for(int v=0;v<cn;v++)if(c[v]>k)k=c[v];k++;
 for(;;){U h[MX];for(int v=0;v<cn;v++)h[v]=0;
  for(int e=0;e<ce;e++){int a=el[e][0],b=el[e][1],d=el[e][2];U x=mix(c[a]+101),y=mix(c[b]+101),z=mix(c[d]+101);h[a]+=mix((y+z)^(y*z));h[b]+=mix((x+z)^(x*z));h[d]+=mix((x+y)^(x*y));}
  int n2[MX];for(int v=0;v<cn;v++){int r=0;for(int u=0;u<cn;u++){int less=c[u]<c[v]||(c[u]==c[v]&&h[u]<h[v]);if(less){int first=1;for(int q=0;q<u;q++)if(c[q]==c[u]&&h[q]==h[u]){first=0;break;}r+=first;}}n2[v]=r;}
  int k2=0;for(int v=0;v<cn;v++){c[v]=n2[v];if(c[v]>k2)k2=c[v];}k2++;if(k2==k)return k;k=k2;}}
static void leaf(int*c){leaves++;G g={{0}};for(int e=0;e<ce;e++){int i=id[c[el[e][0]]][c[el[e][1]]][c[el[e][2]]];g.w[i>>6]|=1ULL<<(i&63);}
 if(!hb){best=g;hb=1;return;}for(int i=0;i<W;i++)if(g.w[i]!=best.w[i]){if(g.w[i]>best.w[i])best=g;return;}}
static void rec(int*c0){int c[MX];for(int v=0;v<cn;v++)c[v]=c0[v];int k=refine(c);if(k==cn){leaf(c);return;}
 int sz[MX]={0};for(int v=0;v<cn;v++)sz[c[v]]++;int t=-1;for(int i=0;i<k;i++)if(sz[i]>1&&(t<0||sz[i]<sz[t]))t=i;
 /* twins: points interchangeable give the same leaves */
 int done[MX],nd=0;for(int v=0;v<cn;v++)if(c[v]==t){int skip=0;for(int q=0;q<nd&&!skip;q++){int u=done[q],ok=1;G a={{0}};for(int e=0;e<ce;e++){int i=id[el[e][0]][el[e][1]][el[e][2]];a.w[i>>6]|=1ULL<<(i&63);}
   for(int e=0;e<ce&&ok;e++){int p[3];for(int j=0;j<3;j++){p[j]=el[e][j];p[j]=p[j]==u?v:p[j]==v?u:p[j];}if(!HAS(&a,id[p[0]][p[1]][p[2]]))ok=0;}skip=ok;}
  if(skip)continue;done[nd++]=v;int d[MX];for(int x=0;x<cn;x++)d[x]=2*c[x]+1;d[v]--;int m[2*MX+2]={0};for(int x=0;x<cn;x++)m[d[x]]=1;int r=0;for(int i=0;i<2*MX+2;i++)if(m[i])m[i]=r++;for(int x=0;x<cn;x++)d[x]=m[d[x]];rec(d);}}
static G canon(const G*g,int n){cn=n;ce=0;for(int i=0;i<n*(n-1)*(n-2)/6;i++)if(HAS(g,i)){el[ce][0]=tr[i][0];el[ce][1]=tr[i][1];el[ce][2]=tr[i][2];ce++;}hb=0;int c[MX]={0};rec(c);return best;}
/* ---- hash set */
typedef struct{G*a;u32*h;U n,cap,hc;}SET;
static U hs(const G*g){U x=1;for(int i=0;i<W;i++)x=mix(x+g->w[i]+0x9E3779B97F4A7C15ULL);return x;}
static void add(SET*s,const G*g){if(2*(s->n+1)>s->hc){s->hc=s->hc?s->hc*2:1024;free(s->h);s->h=calloc(s->hc,4);for(U i=0;i<s->n;i++){U p=hs(s->a+i)&(s->hc-1);while(s->h[p])p=(p+1)&(s->hc-1);s->h[p]=i+1;}}
 U p=hs(g)&(s->hc-1);while(s->h[p]){if(!memcmp(s->a+s->h[p]-1,g,sizeof(G)))return;p=(p+1)&(s->hc-1);}
 if(s->n==s->cap){s->cap=s->cap?s->cap*2:1024;s->a=realloc(s->a,s->cap*sizeof(G));if(!s->a){printf("memory\n");exit(1);}}s->a[s->n++]=*g;s->h[p]=s->n;}
/* ---- extension by a new point n (old points 0..n-1) */
static int nq;static unsigned q[32000];static signed char cap[32000];static int np,pa[153][2],qi[153][3100],qn[153];static int need,md,dg[MX],ld[MX];static G cur;static int nn,ecur;static SET*out;static long links;
/* exactly D link pairs, every old point must reach degree D: branch on a deficient point with fewest available pairs */
static int D;
static void ext(int*av,int na,int d){int left=D-d;
 if(!left){for(int v=0;v<nn;v++)if(dg[v]+ld[v]<D)return;links++;G c=canon(&cur,nn+1);add(out,&c);return;}
 if(na<left)return;int cv[MX]={0},df=0,bv=-1,bs=999;for(int i=0;i<na;i++){cv[pa[av[i]][0]]++;cv[pa[av[i]][1]]++;}
 for(int v=0;v<nn;v++){int x=D-dg[v]-ld[v];if(x>0){df+=x;if(x>left||cv[v]<x)return;if(cv[v]-x<bs){bs=cv[v]-x;bv=v;}}}
 if(df>2*left)return;
 int o[153],m0=0,k=0;if(bv<0){for(int i=0;i<na;i++)o[i]=av[i];k=na;}else{for(int i=0;i<na;i++)if(pa[av[i]][0]==bv||pa[av[i]][1]==bv)o[k++]=av[i];m0=k;for(int i=0;i<na;i++)if(pa[av[i]][0]!=bv&&pa[av[i]][1]!=bv)o[m0++]=av[i];}
 for(int i=0;i<k;i++){int p=o[i];
  int nb[153],m=0;for(int j=0;j<qn[p];j++)cap[qi[p][j]]--;
  for(int j=i+1;j<na;j++){int r=o[j],ok=1;for(int t=0;t<qn[r];t++)if(cap[qi[r][t]]<=0){ok=0;break;}if(ok)nb[m++]=r;}
  int t=id[pa[p][0]][pa[p][1]][nn];cur.w[t>>6]|=1ULL<<(t&63);ld[pa[p][0]]++;ld[pa[p][1]]++;
  ext(nb,m,d+1);
  cur.w[t>>6]&=~(1ULL<<(t&63));ld[pa[p][0]]--;ld[pa[p][1]]--;for(int j=0;j<qn[p];j++)cap[qi[p][j]]++;}}
static int tq[816][1300],tn[816];
static void extend(const G*g,int n,int L){nn=n;cur=*g;ecur=popc(g);need=L-ecur;if(need<0)need=0;
 md=0;while((md+1)*(n+1)<=3*(ecur+md+1)&&md<n*(n-1)/2)md++;if(need>md)return;
 for(int v=0;v<n;v++)dg[v]=ld[v]=0;for(int i=0;i<n*(n-1)*(n-2)/6;i++)if(HAS(g,i))for(int j=0;j<3;j++)dg[tr[i][j]]++;
 for(int i=0;i<nq;i++)cap[i]=S-1;for(int t=0;t<n*(n-1)*(n-2)/6;t++)if(HAS(g,t))for(int x=0;x<tn[t];x++)cap[tq[t][x]]--;
 {long tot=0;for(int i=0;i<nq;i++)tot+=cap[i];if(tot<(long)need*qn[0])return;}
 int av[153],m=0;for(int p=0;p<np;p++){int ok=1;for(int t=0;t<qn[p];t++)if(cap[qi[p][t]]<=0){ok=0;break;}if(ok)av[m++]=p;}
 for(D=need;D<=md;D++)if(D*(n+1)<=3*(ecur+D))ext(av,m,0);}
int main(int c,char**v){init();K=atoi(v[1]);S=atoi(v[2]);int N=atoi(v[3]),M=atoi(v[4]);int L[MX+1];L[N]=M;for(int n=N;n>3;n--)L[n-1]=L[n]-3*L[n]/n;
 SET s={0};G e={{0}};if(L[3]<=0)add(&s,&e);e.w[0]=1;if(S>1)add(&s,&e);
 for(int n=3;n<N;n++){int qk=K-1<n?K-1:n;nq=0;for(int m=0;m<1<<n;m++)if(__builtin_popcount(m)==qk)q[nq++]=m;
  np=0;for(int b=1;b<n;b++)for(int a=0;a<b;a++){pa[np][0]=a;pa[np][1]=b;qn[np]=0;for(int i=0;i<nq;i++)if((q[i]>>a&1)&&(q[i]>>b&1))qi[np][qn[np]++]=i;np++;}
  for(int t=0;t<n*(n-1)*(n-2)/6;t++){tn[t]=0;for(int i=0;i<nq;i++)if((q[i]>>tr[t][0]&1)&&(q[i]>>tr[t][1]&1)&&(q[i]>>tr[t][2]&1))tq[t][tn[t]++]=i;}
  SET o={0};out=&o;links=0;for(U i=0;i<s.n;i++)extend(s.a+i,n,L[n+1]);
  long h[817]={0};int mx=0;for(U i=0;i<o.n;i++){int p=popc(o.a+i);h[p]++;if(p>mx)mx=p;}
  printf("n=%d >=%d: %llu classes, %ld links;",n+1,L[n+1],o.n,links);for(int i=mx;i>=L[n+1]&&i>mx-4&&i>=0;i--)printf(" %d:%ld",i,h[i]);printf("\n");fflush(0);
  free(s.a);free(s.h);s=o;}
 for(U i=0;i<s.n&&i<1;i++){printf("example %d:",popc(s.a+i));for(int t=0;t<816;t++)if(HAS(s.a+i,t))printf(" %d-%d-%d",tr[t][0],tr[t][1],tr[t][2]);printf("\n");}return 0;}
