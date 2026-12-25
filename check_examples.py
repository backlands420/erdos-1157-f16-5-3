"""Direct check of examples.txt: every k-set of points contains at most s-1 triples."""
from itertools import combinations
for line in open('examples.txt'):
    if line[0]=='#':continue
    a,b=line.split(':');k,s,n,m=map(int,a.split());T={tuple(sorted(map(int,t.split('-')))) for t in b.split()}
    assert len(T)==m and all(len(set(t))==3 and 0<=t[0] and t[2]<n for t in T)
    M=[sum(1<<x for x in t) for t in T]
    worst=max(sum((x&~q)==0 for x in M) for q in (sum(1<<x for x in c) for c in combinations(range(n),min(k,n))))
    assert worst<=s-1,(k,s,n);print(f"({k},{s}) n={n}: {m} triples, at most {worst} inside {k} points: ok")
