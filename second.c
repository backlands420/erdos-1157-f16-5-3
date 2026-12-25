/* Second program, written separately from generate.c. Same reduction (delete a point of minimum degree), different parts:
   links are found by include/exclude over the pairs in lexicographic order, and isomorphic copies are removed by an
   invariant plus an explicit isomorphism search (no canonical form). usage: second k s N M */
typedef unsigned long long u64;typedef unsigned u32;
int printf(const char*,...);void*malloc(__SIZE_TYPE__);void*calloc(__SIZE_TYPE__,__SIZE_TYPE__);void*realloc(void*,__SIZE_TYPE__);void free(void*);int atoi(const char*);void exit(int);int fflush(void*);
#define P 16
#define E 48
typedef struct{unsigned char m;unsigned char t[E][3];}H;            /* triples x<y<z */
static int k,s;
static u64 mx(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^x>>30)*0xbf58476d1ce4e5b9ULL;x=(x^x>>27)*0x94d049bb133111ebULL;return x^x>>31;}
/* vertex invariants: three rounds of neighbourhood hashing starting from degree and codegrees */
static u64 inv(const H*h,int n,u64*c){int cd[P][P]={{0}},dg[P]={0};for(int e=0;e<h->m;e++){const unsigned char*t=h->t[e];for(int i=0;i<3;i++){dg[t[i]]++;for(int j=0;j<3;j++)if(i!=j)cd[t[i]][t[j]]++;}}
 for(int v=0;v<n;v++){c[v]=mx(dg[v]);u64 a=0;for(int u=0;u<n;u++)if(u!=v)a+=mx(1000+cd[v][u]);c[v]=mx(c[v]^a);}
 for(int r=0;r<3;r++){u64 d[P];for(int v=0;v<n;v++)d[v]=mx(c[v]);for(int e=0;e<h->m;e++){const unsigned char*t=h->t[e];for(int i=0;i<3;i++)d[t[i]]+=mx(c[t[(i+1)%3]]+c[t[(i+2)%3]]+7);}
  for(int v=0;v<n;v++){u64 a=0;for(int u=0;u<n;u++)if(u!=v)a+=mx(c[u]*31+cd[v][u]);d[v]=mx(d[v]+3*a);}for(int v=0;v<n;v++)c[v]=d[v];}
 u64 z=h->m;for(int v=0;v<n;v++)z+=mx(c[v]);return mx(z);}
static int nn,mp[P],usd[P],ord[P];static unsigned char ta[P][P][P],tb[P][P][P];static u64 ca[P],cb[P];
static int iso(int d){if(d==nn)return 1;int v=ord[d];for(int w=0;w<nn;w++)if(!usd[w]&&ca[v]==cb[w]){int ok=1;for(int i=0;i<d&&ok;i++)for(int j=0;j<i;j++)if(ta[v][ord[i]][ord[j]]!=tb[w][mp[ord[i]]][mp[ord[j]]]){ok=0;break;}
  if(ok){usd[w]=1;mp[v]=w;if(iso(d+1))return usd[w]=0,1;usd[w]=0;}}return 0;}
static void fill(unsigned char t[P][P][P],const H*h,int b){for(int e=0;e<h->m;e++){int x=h->t[e][0],y=h->t[e][1],z=h->t[e][2];t[x][y][z]=t[x][z][y]=t[y][x][z]=t[y][z][x]=t[z][x][y]=t[z][y][x]=b;}}
typedef struct{H*a;u64*i;u32*nx,*hd;u32 n,c,hc;}L;
static void put(L*l,const H*h){u64 z=inv(h,nn,ca);
 if(l->n>=l->c){l->c=l->c?2*l->c:4096;l->a=realloc(l->a,(u64)l->c*sizeof(H));l->i=realloc(l->i,8ULL*l->c);l->nx=realloc(l->nx,4ULL*l->c);free(l->hd);l->hc=l->c;l->hd=calloc(l->hc,4);if(!l->a||!l->hd){printf("memory\n");exit(1);}for(u32 i=0;i<l->n;i++){u32 b=l->i[i]&(l->hc-1);l->nx[i]=l->hd[b];l->hd[b]=i+1;}}
 u32 b=z&(l->hc-1);int f=0;
 for(u32 q=l->hd[b];q;q=l->nx[q-1])if(l->i[q-1]==z&&l->a[q-1].m==h->m){if(!f){f=1;fill(ta,h,1);for(int i=0;i<nn;i++)ord[i]=i;for(int i=0;i<nn;i++)for(int j=i+1;j<nn;j++){int x=0,y=0;for(int u=0;u<nn;u++){x+=ca[u]==ca[ord[i]];y+=ca[u]==ca[ord[j]];}if(y<x){int t=ord[i];ord[i]=ord[j];ord[j]=t;}}}
  inv(l->a+q-1,nn,cb);fill(tb,l->a+q-1,1);int r=iso(0);fill(tb,l->a+q-1,0);if(r){fill(ta,h,0);return;}}
 if(f)fill(ta,h,0);l->a[l->n]=*h;l->i[l->n]=z;l->nx[l->n]=l->hd[b];l->hd[b]=++l->n;}
static int room[1<<(P-1)];static int prs[120][2],npr,lst[120][1300],nl[120],deg[P],D;static H cur;static L*out;
static void go(int i,int left){                     /* pairs are ordered by first point; deg = degree in H + link so far */
 if(npr-i<left)return;
 if(i>0){int a=prs[i-1][0],b=i<npr?prs[i][0]:nn;for(int v=a;v<b&&v<nn-1;v++)if(deg[v]<D)return;}
 if(!left){for(int v=0;v<nn-1;v++)if(deg[v]<D)return;put(out,&cur);return;}
 if(i==npr)return;
 int a=prs[i][0],b=prs[i][1],ok=1;for(int j=0;j<nl[i];j++)if(!room[lst[i][j]]){ok=0;break;}
 if(ok){for(int j=0;j<nl[i];j++)room[lst[i][j]]--;cur.t[cur.m][0]=a;cur.t[cur.m][1]=b;cur.t[cur.m++][2]=nn-1;deg[a]++;deg[b]++;go(i+1,left-1);deg[a]--;deg[b]--;cur.m--;for(int j=0;j<nl[i];j++)room[lst[i][j]]++;}
 int rest=0;for(int j=i+1;j<npr&&prs[j][0]==a;j++)rest++;if(deg[a]+rest>=D)go(i+1,left);}
int main(int c,char**v){k=atoi(v[1]);s=atoi(v[2]);int N=atoi(v[3]),M=atoi(v[4]),low[P+1];low[N]=M;for(int n=N;n>1;n--)low[n-1]=low[n]-3*low[n]/n;
 L l={0};H e;e.m=0;nn=3;if(low[3]<=0)put(&l,&e);e.m=1;e.t[0][0]=0;e.t[0][1]=1;e.t[0][2]=2;put(&l,&e);
 for(int n=4;n<=N;n++){L o={0};nn=n;out=&o;npr=0;int sz=k-1<n-1?k-1:n-1;for(int a=0;a<n-1;a++)for(int b=a+1;b<n-1;b++){prs[npr][0]=a;prs[npr][1]=b;nl[npr]=0;for(int m=0;m<1<<(n-1);m++)if(__builtin_popcount(m)==sz&&(m>>a&1)&&(m>>b&1))lst[npr][nl[npr]++]=m;npr++;}
  for(u32 x=0;x<l.n;x++){int d0[P]={0},p[P],r[P];for(int f=0;f<l.a[x].m;f++)for(int j=0;j<3;j++)d0[l.a[x].t[f][j]]++;for(int i=0;i<n-1;i++)p[i]=i;for(int i=0;i<n-1;i++)for(int j=i+1;j<n-1;j++)if(d0[p[j]]<d0[p[i]]){int t=p[i];p[i]=p[j];p[j]=t;}for(int i=0;i<n-1;i++)r[p[i]]=i;
   cur.m=l.a[x].m;for(int m=0;m<1<<(n-1);m++)room[m]=s-1;u32 tm[E];
   for(int f=0;f<cur.m;f++){int q[3];for(int j=0;j<3;j++)q[j]=r[l.a[x].t[f][j]];for(int i=0;i<2;i++)for(int j=0;j<2;j++)if(q[j]>q[j+1]){int t=q[j];q[j]=q[j+1];q[j+1]=t;}for(int j=0;j<3;j++)cur.t[f][j]=q[j];tm[f]=1u<<q[0]|1u<<q[1]|1u<<q[2];
    u32 rs=((1u<<(n-1))-1)&~tm[f];for(u32 b=rs;;b=(b-1)&rs){if(__builtin_popcount(b)==sz-3)room[b|tm[f]]--;if(!b)break;}}
   for(D=low[n]-cur.m>0?low[n]-cur.m:0;D<=npr;D++){if(D*n>3*(cur.m+D))break;for(int i=0;i<n-1;i++)deg[i]=d0[p[i]];go(0,D);}}
  int hi=0;long h[E+1]={0};for(u32 x=0;x<o.n;x++){h[o.a[x].m]++;if(o.a[x].m>hi)hi=o.a[x].m;}
  printf("n=%d >=%d: %u classes;",n,low[n],o.n);for(int i=hi;i>=low[n]&&i>=0&&o.n;i--)printf(" %d:%ld",i,h[i]);printf("\n");fflush(0);free(l.a);free(l.i);free(l.nx);free(l.hd);l=o;}
 return 0;}
