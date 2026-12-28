# Integral position of the pinned torus chart

`IntegralPositionStatement` supplies the integral position hypothesis used in
`RamifiedSphericalStatement`. It is a coordinate comparison derived for the
hyperspecial subgroup argument of Kottwitz, *Stable trace formula: elliptic
singular terms*, Proposition 7.5, pp. 387–389.

Let $F$ be a nonarchimedean local field of characteristic zero with its
valuation and topology. Write $R=\mathcal O_F$, $K=\overline F$ and let $B$
be the integral closure of $R$ in $K$. Fix `M : DiagramPinned F K` and an
integral model $N$ over $R$ of its ambient group $G$. Suppose a commutative
group scheme $T$ over $R$ is a relative torus, $i:T\to N$ is a closed
subgroup, and an isomorphism $e:T_F\simeq T_{\rm pin}$ identifies the
generic fibre of $i$ with the pinning torus inclusion composed with $e$.

For every group homomorphism $P$ from the group of homomorphisms
$X\to K^\times$ to $G(K)$ satisfying `IsPinnedEvaluation M P` for the
pinned character lattice $X$, the conclusion is `HasIntegralPosition N P`.
Explicitly, $K$ is the fraction field of $B$ and there exist a finite set
$J$, an integral basis $(b_j)_{j\in J}$ of $X$ and a closed inclusion
$u:\mathbb G_{m,B}^J\to N_B$ such that for every $p:X\to K^\times$,
$P(p)$ is the generic image of $(p(b_j))_j$ under $u$, read in $G(K)$ via
the coefficient comparison. This identifies the chart used for inertia
with coordinates in which unit values can be tested in the integral model.
