# Compact Whittaker types with a uniform quadratic conductor

`WhittakerLevelStatement` combines the type construction of
`Tempered.WhittakerCoordinates.compactType` and the intertwining test of
`Tempered.BracketPhaseStatement` with a conductor estimate for
`ChartPushStatement`. The motivation is the deep character comparison
(5.11) and the use of a larger lattice in Varma, *On descent and the
generic packet conjecture*, Remark 5.25 and Lemma 5.28(a), pp. 141–142.

Let $E$ be a normed space over a nontrivially normed field $F$ of
characteristic zero, $L$ a compact open additive subgroup, $W$ a
neighborhood of zero, and $t_n\in F^\times$ tending to zero. On a
Hausdorff topological group $G$ with measurable structure and measure
$\mu$, take a chart $e$ from $E$ and a monoid map $\rho$ into a normed
ring. Suppose $\|v\|=O(\|\rho(e(v))-1\|)$ near zero.

There is a constant $c>0$ such that for all large $n$ the following
holds. Write $B=t_n L$. Let $U,Q$ be closed subgroups with a locally
constant character $\chi$ on $U$. Suppose `WhittakerCoordinates` holds
for these factors, open subgroup $K$, conjugator $a$, chart $e$, lattice
$B$, larger subgroup $M$, radical subgroup $Z$, error subgroup $J$,
bracket $b$ and additive character $\alpha$. In particular the compact
group is $a e(B) a^{-1}$, its factors are given, and the positive
character has the prescribed inverse phase on $B\cap(2B+Z)$.
Assume $\alpha$ is trivial on $t_n^2 W$.

Then there exists a compact type $C$ for $\mu$ with group $K$ and
factorization `C.Factored U χ Q`. Its test pulled back by conjugation by
$a$ has `CommonPhase` with $\mu(K)^{-1}\alpha$ on $B$, using the Lean
real volume and complex inverse conventions. Moreover

$$\|\rho(a^{-1}ka)-1\|\le c\|t_n\|^2\quad\Longrightarrow\quad
\eta_C(k)=1\qquad(k\in K).$$

For every additive map $q:E\to E$ preserving $B$ and vanishing on $Z$,
if $2v\in B$, $q(v)=v$ and $a e(v)a^{-1}$ intertwines $C$, then
$a e(v)a^{-1}\in K$. The constant and bound on $n$ are uniform in all
coordinate data chosen after $n$. The bracket, duality, factorization and
deep comparison in `WhittakerCoordinates` remain hypotheses.
