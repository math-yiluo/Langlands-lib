# Tempered factors of archimedean Levi subgroups

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (*Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §1.7 and §2.5, TeX source lines 3194–3196;
source `agikms-2410-13504-v3-pdf`) write an irreducible tempered representation of a Levi
subgroup $M\cong\prod_k\mathrm{GL}_{n_k}(E)\times G_0$ as
$\tau_1\boxtimes\cdots\boxtimes\tau_m\boxtimes\pi_0$ with irreducible tempered $\tau_k$ and
$\pi_0$. This module proves, for the archimedean fields, that the factors of such a tensor
product are tempered.

Temperedness is the Library's `Langlands.RealReductive.IsTempered R π μ`: $\pi$ is unitary on
the subgroup ${}^0G$ (`R.zeroGroup`) and, for every real $p>2$, the coefficients
$g\mapsto\langle v,\pi(g)w\rangle$ of vectors $v,w$ finite under the maximal compact subgroup
$K$ (`R.maximalCompact`) lie in $L^p$ of the Haar measure $\mu$ on ${}^0G$ (Knapp 1986,
§VII.11 and Theorem 8.53 (a), with ${}^0G$ in place of $G$). Tensor products are described by
`HilbertRepresentation.TensorRealization` (module
`Langlands.Representation.RealReductive.TensorRealization`), a multilinear map $\Phi$ on pure
tensors.

## General facts

* `map_mem_zeroGroup`: a continuous homomorphism $G\to G'$ of groups with real reductive
  structures maps ${}^0G$ into ${}^0G'$, because a continuous real character of $G'$ composed
  with the homomorphism is a continuous real character of $G$.
* `exists_ne_zero_mem_kFiniteVectors`: a nonzero Hilbert representation has a nonzero
  $K$-finite vector, since the $K$-finite vectors are dense.
* `mem_kFiniteVectors_of_le`: $K$-finite vectors are $K'$-finite for every subgroup
  $K'\le K$.
* `mem_kFiniteVectors_of_restrictHom`: if $f:G'\to G$ has a right inverse, a vector finite
  under $f^{-1}(K)$ for the restriction of $\pi$ along $f$ is $K$-finite for $\pi$.

## Tempered tensor factors

`isTempered_factor_of_tensorRealization`: let $f:\prod_jG_j\to M$ be an isomorphism of
topological groups with continuous inverse $g$, $M$ and $G_i$ carrying real reductive
structures `RM` and `Ri`. Let $\pi$ be a nonzero representation of $M$, tempered for a Haar
measure $\mu$ on ${}^0M$, such that $\pi\circ f$ is the completed tensor product of
representations $\tau_j$ of the $G_j$. Suppose that the coordinates $g(m)_j$ of every $m$ in
the maximal compact subgroup of $M$ lie in subgroups $K_j\le G_j$, that $K_i$ lies in the
maximal compact subgroup of `Ri`, and that every $\tau_j$, $j\ne i$, has a nonzero
$K_j$-finite vector. Then $\tau_i$ is tempered for every Haar measure $\nu$ on ${}^0G_i$.

The proof uses the projection $p:{}^0M\to{}^0G_i$, $m\mapsto g(m)_i$, and the inclusion
$s:{}^0G_i\to{}^0M$, $x\mapsto f(1,\dots,x,\dots,1)$; both land in the zero groups by
`map_mem_zeroGroup`.

* Unitarity: $\pi(s(x))$ preserves inner products, so $\tau_i(x)$ does
  (`TensorRealization.inner_action_factor` in the module
  `Langlands.Representation.RealReductive.TensorTempered`).
* Coefficients: fix nonzero $K_j$-finite vectors $y_j$, $j\ne i$, and let $y(v)$ be $y$ with
  $v$ in the slot $i$. For $K$-finite vectors $v,w$ of $\tau_i$, the vectors $\Phi(y(v))$ and
  $\Phi(y(w))$ are $K$-finite for $\pi$ (`TensorRealization.map_mem_kFiniteVectors` and the
  general facts above), so their coefficient lies in $L^p(\mu)$. Then
  `TensorRealization.memLp_coefficient_factor` gives that
  $x\mapsto\langle v,\tau_i(x)w\rangle$ lies in $L^p(\nu)$. That result compares $\nu$ with
  the measure $A\mapsto\mu(p^{-1}A\cap S)$ on ${}^0G_i$ for a suitable open set $S$, so only
  the uniqueness of Haar measure on ${}^0G_i$ is used, not on products.

## Block models

For a family of groups $A_k$ and a group $H$, `LeviFactor A H` (module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors`) is the family indexed by
`Option ι` with $A_k$ at `some k` and $H$ at `none`, and `IsHilbertBlockModel A H e π τ σ`
says that $\pi$ pulled back along $e:\prod_kA_k\times H\cong M$ is the completed tensor product
of the $\tau_k$ and $\sigma$.

* `leviSubgroups Kf KH`: the subgroups $K_k$ of the $A_k$ and $K_H$ of $H$ as a family over
  `Option ι`.
* `leviProduct e` and `leviCoordinates e`: the isomorphism
  $\prod_o\mathrm{LeviFactor}(o)\to M$ underlying the pullback, and its inverse;
  `continuous_leviProduct`, `continuous_leviCoordinates`, `leviProduct_leviCoordinates` and
  `leviCoordinates_leviProduct` record that they are continuous and mutually inverse.
* `IsHilbertBlockModel.isTempered_factor`: if $\pi\ne0$ is tempered for a Haar measure on
  ${}^0M$, the coordinates of the maximal compact subgroup of $M$ lie in the $K_k$ and $K_H$,
  the subgroup of the factor $o$ lies in the maximal compact subgroup of a real reductive
  structure on that factor, and every $\tau_k$ and $\sigma$ has a nonzero vector finite under
  its subgroup, then the factor $o$ ($\tau_k$ for $o=$ `some k`, $\sigma$ for $o=$ `none`) is
  tempered for every Haar measure on its zero group. This is
  `isTempered_factor_of_tensorRealization` for $f=$ `leviProduct e`.

## Levi subgroups of `Sp_{2n}` and `SO_{2n+1}`

For a family `b` (symplectic or odd orthogonal), cuts `c` of $n$ and $K=\mathbb R$ or
$\mathbb C$, `bcLeviEquiv b n K hp c` identifies $\prod_k\mathrm{GL}_{w_k}(K)\times
G_{n-\ell}(K)$, $w_k$ the block widths `c.width k` and $\ell$ = `c.last`, with the standard Levi
subgroup of `bcStandard b n K hp c`; the Levi matrix of $(a,h)$ is block diagonal with diagonal
blocks $a_k$, $h$ and the inverse transposes of the $a_k$.

* `leviHom_star_mul_self`: if the Levi matrix $X$ of $(a,h)$ satisfies $X^*X=1$, then
  $a_k^*a_k=1$ for every $k$ and $h^*h=1$, by comparing diagonal blocks.
* `bcLeviEquiv_symm_mem_maximalCompact`: the coordinates of an element of the maximal compact
  subgroup of the standard Levi subgroup are unitary blocks and an element of the maximal
  compact subgroup of the residual group. The maximal compact subgroups are those of the
  involution $X\mapsto X^*$ (`RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self`).
* `bcReal_isTempered_factors`: let $\pi\ne0$ be a representation of the real standard Levi
  subgroup, tempered for a Haar measure on its zero group, with a block model $\tau,\sigma$
  along `bcLeviEquiv`. Then every $\tau_k$ is tempered for every Haar measure on the zero group
  of `glReal (c.width k)` (the matrices with $|\det g|=1$), and $\sigma$ is tempered for every
  Haar measure on the zero group of `bcReal b (n - c.last)`.
* `bcComplex_isTempered_factors`: the same over $\mathbb C$, with `glComplex` and `bcComplex`.

Both apply `IsHilbertBlockModel.isTempered_factor` with $K_k$ and $K_H$ the maximal compact
subgroups of the blocks and of the residual group; the nonzero finite vectors come from
`exists_ne_zero_mem_kFiniteVectors`, since the factors of a nonzero tensor product are nonzero
(`TensorRealization.nontrivial_factor`).

This module does not treat the unitary groups, the even orthogonal groups or the converse
(that a tensor product of tempered factors is tempered).
