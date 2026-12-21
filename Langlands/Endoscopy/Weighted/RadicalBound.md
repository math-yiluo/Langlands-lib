# Compact bounds for twisted conjugation along a contracting radical

`RadicalBoundStatement` gives a topological criterion for the compactness
needed in the equisingular orbital integrals of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2,
pp. 185–186 and II.4.5, pp. 304–305. This is a derived statement. The
argument by contraction below explains its origin. This file does not
prove it.

Let $B$ be a topological twisted space $X$ for a locally compact Hausdorff
group $G$, with $X$ Hausdorff. Use right conjugation $x\mapsto n^{-1}xn$.
In `ContractingRadical` the map
$$
  Y\times N\longrightarrow X,\qquad (y,n)\longmapsto n\iota(y)
$$
is a closed embedding, with $N$ a closed subgroup. The automorphisms
$\operatorname{Ad}(\iota(y))$ preserve $N$ in the forward direction.
There is an element $t$ commuting with every $\iota(y)$ such that
$\sigma(n)=tnt^{-1}$ sends $N$ into $N$ and its powers contract compact
subsets of $N$ uniformly to the identity. For a dynamic radical the last
condition has the form of
`DynamicUnipotentContainment.eventually_cocharPoint_pow_conj_mem_ambient`
in `Langlands.BruhatTits.Unipotent.CocharacterContraction`. Fixing all
Levi points is a separate requirement on the contracting element.

Let $\pi:Y\to C$ be continuous with $C$ Hausdorff. At each $y$ with
$\pi(y)=c$, `IsolatedRadical` requires the identity to be isolated in
$N\cap G_{\iota(y)}$, where the latter group denotes the full stabilizer.
Under these hypotheses `DisplacementBoundStatement` says that for compact
$L\subset Y$ and $T\subset G$ there is a neighborhood of $c$ on which
$$
 y\in L,\quad n\in N,\quad d_y(n)=n^{-1}\operatorname{Ad}(\iota(y))(n)\in T
$$
force $n$ to lie in one compact subset of $G$.

Indeed $d_y$ commutes with $\sigma$. A stabilizing element at class $c$
remains in the stabilizer under contraction, so isolation and injectivity
force it to equal one. Take a compact neighborhood $W$ of one in $G$.
The first iterate of $n$ entering $W$, if its index is positive, lies in
the compact set
$$
  (N\cap W)\setminus\sigma(\operatorname{int} W).
$$
This set misses one. The image of its product with $L$ under
$(y,m)\mapsto(\pi(y),d_y(m))$ is compact and misses $(c,1)$. Thus for
classes near $c$ those displacements stay outside a fixed neighborhood
of one. Uniform contraction of $N\cap T$ bounds the first entry index.
Finitely many inverse images of $W$ under powers of $\sigma$ suffice.

`ConjugationBoundStatement` only prescribes a compact set containing
$n^{-1}\iota(y)n$. The closed chart gives compact bounds for $y$ and
$d_y(n)$ because $n^{-1}\iota(y)n=d_y(n)\iota(y)$. The first assertion
then gives the simultaneous bounds for $y$ and $n$ near $c$.
