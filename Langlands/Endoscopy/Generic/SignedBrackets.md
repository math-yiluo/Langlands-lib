# Commutator pairings in signed triangular coordinates

`SignedBracketsStatement` supplies the Lie algebra hypotheses of
`ExponentialFiltrationStatement` in any coordinates of the kind given by
`SignedSplittingStatement`. Over a finite extension $E/F$ in characteristic
zero take an involutive field automorphism over $F$ and its signed adjoint
$S$. Write $Z$ for the opposite unit shift, $P$ for strict upper projection
and $B$ for the field trace of matrix product trace, all in size $n+1$.

Suppose a linear equivalence $i:(X\times Y)\times T\to M_{n+1}(E)$
identifies $-S$ with $(m,t)\mapsto(-m,t)$, $P$ with
$((x,y),t)\mapsto((x,0),qt)$ and $Z$ with $(0,z)$. Write $\beta_0$ for
the pullback of $B$. There are a biadditive bracket $b$ transporting
matrix commutators and a bracket $b'$ on $T$ with
$b((0,v),(0,w))=(0,b'(v,w))$. The form $\beta$ induced on $T$ is
symmetric and nondegenerate and $\beta_0((0,z),(m,v))=\beta(z,v)$.

There are a symmetric nondegenerate form $\gamma$ on $X\times Y$ and
endomorphisms $d,d'$ of the moving and fixed spaces with
$$
\beta_0((0,z),b((m,v),(r,w)))=\gamma(dm,r)+\beta(d'v,w).
$$
Here $i(0,d'v)=[Z,i(0,v)]$ and $\beta(d'v,w)=\beta(z,b'(v,w))$.
Both summands are skew-symmetric in their respective variables. For
each summand applying its projection to the first argument has the same
effect as applying the complementary projection to the second. The two
projections are $(x,y)\mapsto(x,0)$ and the idempotent $q$. They vanish
on $\ker d$ and $\ker d'$ respectively. Finally $\beta(z,v)=0$ whenever
$qv=0$.

These formulas come from the orthogonality and cyclicity of `SignedTraceStatement`
and the complementary projection and centralizer identities of `SignedShiftStatement`.
