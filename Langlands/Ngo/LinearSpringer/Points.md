# Points of the affine Springer fibre of the general linear group

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.2, printed p. 40, describes the points of the affine Springer
fibre over the base field as a set of cosets:
$$M_v(a,k)=\{g\in G(F_v)/G(\mathcal O_v)\mid \operatorname{ad}(g)^{-1}\gamma_0\in\mathfrak g(\mathcal O_v)\},$$
where $\gamma_0$ is the Kostant section of $a$. The same description is
recalled in the proof of Proposition 3.7.1, printed p. 46. §3.6, printed
pp. 45–46, studies the case $G=\mathrm{GL}(r)$. This module writes out these
coset sets for $\mathrm{GL}_n$ over the disc $K[[t]]$ with fraction field
$K((t))$, for an arbitrary field $K$. In Ngô's application $K$ is the
algebraic closure $\bar k$ of the residue field.

## Definitions

All declarations are in the namespace `Langlands.Ngo.LinearSpringer`.

- `integralGL K n` is the image of $\mathrm{GL}_n(K[[t]])$ in
  $\mathrm{GL}_n(K((t)))$ under the coefficient map.
- `Grassmannian K n` is the quotient $\mathrm{GL}_n(K((t)))/\mathrm{GL}_n(K[[t]])$
  by left cosets $g\,\mathrm{GL}_n(K[[t]])$. These are the points of the affine
  Grassmannian of $\mathrm{GL}_n$ over $K$.
- `HasIntegralEntries A` says that a matrix over $K((t))$ has all entries in
  $K[[t]]$, and `reduction A` reduces a matrix over $K[[t]]$ modulo $t$.
- `IsRegularMatrix A` says that the centralizer of a square matrix $A$ over a
  field has dimension $n$. This is the regularity condition on the Lie algebra
  $\mathfrak{gl}_n$: the centralizer of any element has dimension at least the
  rank $n$, and the regular elements are those where equality holds.
- `adInv g γ` is $g^{-1}\gamma g$ for $\gamma$ over $K[[t]]$, computed over
  $K((t))$.
- `springerPoints γ` is the set of cosets $g\,\mathrm{GL}_n(K[[t]])$ with
  $g^{-1}\gamma g$ integral. Integrality does not depend on the
  representative $g$ of the coset, because $h^{-1}(g^{-1}\gamma g)h$ is
  integral exactly when $g^{-1}\gamma g$ is, for $h$ in $\mathrm{GL}_n(K[[t]])$.
- `regularSpringerPoints γ` is the set of cosets for which $g^{-1}\gamma g$ is
  integral with regular reduction modulo $t$. This is the regular part
  $M^{\mathrm{reg}}_v(a)$, on which the section $\operatorname{ad}(g)^{-1}\gamma_0$
  takes values in the regular locus of $\mathfrak{gl}_n$ over the closed point.
- `centralizerGL γ` is the subgroup of invertible matrices commuting with
  $\gamma$, over any commutative ring.
- `localPicard γ` is the centralizer of $\gamma$ in $\mathrm{GL}_n(K((t)))$
  modulo its intersection with $\mathrm{GL}_n(K[[t]])$. When the reduction of
  $\gamma$ is regular, the centralizer group scheme of $\gamma$ over the disc is
  the regular centralizer $J_a$ of §3.3, printed p. 41. Then this quotient is
  $J_a(K((t)))/J_a(K[[t]])$, the group of $K$-points of the local Picard
  group $P_v(J_a)$, which acts on the Springer fibre by left multiplication.
- `standardLattice K n` is the lattice $K[[t]]^n$ in $K((t))^n$, and
  `latticeOf g` is its image $g\,K[[t]]^n$ under the matrix $g$.

## Scope

The matrix $\gamma$ is an arbitrary square matrix over $K[[t]]$. Ngô takes
$\gamma_0=\epsilon(a)$, the Kostant section of a characteristic polynomial
$a$ with regular semisimple generic fibre. This module imposes no condition on
$\gamma$. Results about these sets state their hypotheses on $\gamma$, such as
its characteristic polynomial and the regularity of its reduction.

The definitions describe sets of points, not the ind-scheme structure of
the affine Springer fibre. The comparison of cosets with lattices in
$K((t))^n$ is the statement `GrassmannianLatticeStatement`.
