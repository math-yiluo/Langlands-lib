# The central element −1 on representations of GL_n(ℝ) and GL_n(ℂ)

The scalar matrix $-I_n$ acts on the irreducible $(\mathfrak g,K)$-module
of a block with Langlands parameter `ds` by the determinant of the
standard Weil parameter of `ds`. Over $\mathbb R$ the determinant is evaluated at
`RealWeil.j`, and over $\mathbb C$ at $-1\in$ `ComplexWeil`. This is the
archimedean case of the compatibility of the local Langlands
correspondence for general linear groups with central characters, in the
form used in AGIKMS, arXiv:2410.13504v3, Appendix A.6, proof of
Lemma A.6.1, pp. 153–154. There $u\in W_F$ maps to $-1$ under
$W_F^{\mathrm{ab}}\cong F^\times$. For the correspondences see Knapp,
*Local Langlands correspondence: the archimedean case* (1994),
(3.1)–(3.5) and Theorem 2, pp. 401–403, for $\mathrm{GL}_s(\mathbb R)$,
and §4, (4.1)–(4.5) and Theorems 4–5, pp. 405–406, for
$\mathrm{GL}_s(\mathbb C)$. The real parameter condition uses nonincreasing
$\operatorname{Re} t_j$ as explained in [the real standard parameter reduction](RealGenericParameterReduction.md).
Knapp's (2.5), p. 400, prints $\operatorname{Re} t_j/n_j$ for a block of
size $n_j$. Both orders tie all tempered exponents. The scalar calculation
uses neither temperedness nor an ordering of the blocks.

## Irreducible (𝔤, K)-modules

`IsIrreducibleGKModule.eq_smul_of_image` is a Schur-type argument. Let
$z\in K$ be central in $K$ and let its action commute with the Lie algebra
action. Then $\ker(\rho(z)-c)$ is a $(\mathfrak g,K)$-submodule. If it
contains the image of a nonzero linear map, irreducibility makes it the
whole module.

The element $-1$ of $\mathrm O(n)$ or $\mathrm U(n)$ is central
(`neg_one_mul_comm_unitaryGroup`) and conjugation by it fixes every matrix
(`coe_neg_one_conj_unitaryGroup`). The compatibility axiom of a real or
complex $(\mathfrak g,K)$-module therefore shows that $\rho(-1)$ commutes
with the Lie algebra action (`IsRealGKModule.neg_one_comm`,
`IsComplexGKModule.neg_one_comm`). For the complexified Lie algebra the
argument goes through pure tensors.

## Standard modules

The transformation law for the normalized principal series gives
$$
 f(\operatorname{diag}(a)\,u\,g)
 =\delta_B^{1/2}(\operatorname{diag}(a))\Bigl(\prod_i\chi_i(a_i)\Bigr)f(g)
$$
for upper unipotent $u$. Take $u=1$ and every $a_i=-1$. The absolute
values in the modulus are all one (`principalSeriesCharacter_neg_one`).
The diagonal matrix is $-I$ (`diagonalUnits_neg_one`), which commutes
with $g$. Thus $f(g(-I))=\bigl(\prod_i\chi_i(-1)\bigr)f(g)$
by `principalSeries_apply_mul_neg_one`.

The real standard module lies in the principal series for the position
characters of `ds` (`realStandardModule_le_principalSeries`). A real
character block of rank one contributes its value at $-1$. For a rank-two
block induced from $\chi(z)=(z/|z|)^l|z|^{2t}$, the two position
characters at $-1$ give
$$
 (-1)^{|l|+1}\cdot 1=-\chi(-1)
$$
by `complexCharacter_neg_one`. The minus sign agrees with the determinant
of the Weil action of $j$, which exchanges the two coordinates and
multiplies one by $\chi(-1)$ (`RealBlock.coe_determinant_induced` and
`ArchimedeanDual.det_realBlock`). Positions beyond the rank contribute
$1$. Hence the product of the position characters at $-1$ is
the product of the block determinants at $-1$
(`prod_realPositionCharacter_neg_one`). The Library's
`ArchimedeanDual.det_realModel` identifies this product with the
determinant of `realModel ds` at `RealWeil.j`.

For $\mathrm{GL}_n(\mathbb C)$ the product is that of the characters of
`ds` at $-1$ (`prod_complexPositionCharacter_neg_one`).
`ArchimedeanDual.det_complexModel` identifies it with the determinant of
`complexModel ds` at $-1$. Together these give `realStandardRep_neg_one`
and `complexStandardRep_neg_one`. On the $K$-finite functions of the
standard module, $-1\in K$ acts by the determinant. The rank of `ds` is
assumed to be at most $n$.

## Modules with a Langlands parameter

A standard-module intertwiner carries this scalar action into the target
(`IsRealStandardIntertwiner.neg_one_apply`,
`IsComplexStandardIntertwining.neg_one_apply`). The Schur-type argument
then gives `IsRealGKModule.neg_one_eq_smul` and
`IsComplexGKModule.neg_one_eq_smul`. On an irreducible
$(\mathfrak g,K)$-module receiving a nonzero intertwiner from the standard
module of `ds`, $-1$ acts by the determinant.

For a `Block` whose $(\mathfrak g,K)$-module of $K$-finite functions is
irreducible, `IsRealLanglandsParameter` and `IsComplexLanglandsParameter`
supply the nonzero intertwiner and the rank condition. This gives
`Block.gkRep_neg_one_of_realLanglandsParameter` and
`Block.gkRep_neg_one_of_complexLanglandsParameter`.

## Representations by bounded operators

Let $\pi$ be a representation of $\mathrm{GL}_n(F)$ by bounded operators
on a normed space. Suppose it is infinitesimally equivalent to the block
(`IsInfinitesimallyEquivalent`). The equivalence is a linear bijection of
smooth $K$-finite vectors with the block's $K$-finite functions that
intertwines $K$. Hence $\pi(-1)$ acts by the same scalar on the smooth
$K$-finite vectors (`Block.neg_one_apply_of_infinitesimallyEquivalent`).
The action extends to the whole space in two cases.

* If the smooth $K$-finite vectors are dense, both sides are continuous
  and agree on a dense subspace (`eq_smul_one_of_dense`,
  `Block.neg_one_eq_of_dense`).
* If $\pi$ is topologically irreducible, the kernel of $\pi(-1)-c$ is a
  closed invariant subspace, since $-1$ is central in $\mathrm{GL}_n(F)$.
  It contains a nonzero vector, so it is everything
  (`eq_smul_one_of_isTopologicallyIrreducible`,
  `Block.neg_one_eq_of_isTopologicallyIrreducible`). The block is nonzero
  because its module is irreducible.

For topologically irreducible representations the resulting formulas in
`neg_one_eq_realDeterminant` and `neg_one_eq_complexDeterminant` are
$$
 \pi(-I_n)=\det\bigl(\mathrm{realModel}\ ds\bigr)(j)\cdot 1,\qquad
 \pi(-I_n)=\det\bigl(\mathrm{complexModel}\ ds\bigr)(-1)\cdot 1 .
$$
The action of a `HilbertRepresentation` is by bounded operators, and
`HilbertRepresentation.IsIrreducible` is topological irreducibility.

On `Block.space` itself the computation concerns only the $K$-finite
functions. The extension to every vector uses the separate normed
representation and its infinitesimal equivalence to the block.
