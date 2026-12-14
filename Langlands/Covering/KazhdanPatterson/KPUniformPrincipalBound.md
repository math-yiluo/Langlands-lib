# Uniform lower bound at deep principal levels

`kpUniformPrincipalBound` proves `KPUniformPrincipalBoundStatement`. Let $F$ be
a nonarchimedean local field with integer ring $O$, uniformizer $u$ and residue
cardinality $q$. Write $d=r+1$ and $K_j$ for the principal subgroup of
$\mathrm{GL}_d(F)$ at depth $j$. For an open continuous homomorphism $p$ from
a topological group $E$ to this matrix group, fix a compact open subgroup
$S\subseteq E$ on which $p$ is injective. Take any $j>0$ with $K_j\subseteq p(S)$.
Write $S_m=S\cap p^{-1}(K_m)$, defined as `PrincipalLayer.upstairs`.

Let $b$ lift the diagonal with entries $u^i$ for $0\le i<d$. Suppose a subset
$U\subseteq E$ satisfies $bUb^{-1}\subseteq U$ and contains all elements
sufficiently close to the identity that project to upper unitriangular matrices.
Let $\Phi$ be an additive character for which the annihilator of $O$ is $O$.
Suppose an admissible complex representation $\rho$ has a nonzero linear form
transforming on $U$ by $\Phi$ applied to the first superdiagonal sum of the
projection. Then for all sufficiently large $m$,
$$
\dim \rho^{S_{2m}}\ \ge\ q^{(m-j)d(d-1)}.
$$
The threshold may depend on the representation. The same $j$ works for all
representations with these data.

## Proof

The argument refines the diagonal translation in `KPPrincipalDiagonalBound`.
Lift $K_j$ homomorphically to $S$ by uniqueness. Choose $v$ detected by the
form. By smoothness and continuity of conjugation, on a small neighborhood
of the identity the elements fix $v$, their conjugates by $b$ belong to $S$,
and those projecting to upper unitriangular matrices belong to $U$. Openness
of $p$, its injectivity on $S$, and cofinality of the principal subgroups
put all of $S_m$ inside this neighborhood for sufficiently large $m$.

The lower triangular calculation now takes place at depth $m$. Conjugation
by $b$ preserves the lifted lower triangular part there by injectivity on $S$.
Thus $\rho(b^{-2m})v$ is fixed by that part. The form composed with
$\rho(b^{2m})$ transforms on the upper part by the primitive quotient
character, by the adjacent entry calculation. Compactness and smoothness
give finite orbits, and admissibility gives finite-dimensional fixed spaces.
Apply `kpPrincipalWhittakerBound` to the action of the entire lifted $K_j$.
Its image at depth $2m$ is exactly $S_{2m}$. Multiplication by $u^j$ identifies
$O/(u^{m-j})$ with the image of $(u^j)$ in $O/(u^m)$, whose cardinality is
therefore $q^{m-j}$ by the prime-power ideal norm formula.
