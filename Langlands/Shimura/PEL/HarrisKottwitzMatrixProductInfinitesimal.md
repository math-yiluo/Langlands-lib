# The infinitesimal character of the product realization

Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, §1, p. 655, identifies the real points of the
multiplier-one group with a product of unitary groups, and on p. 657 specifies
the discrete-series packet by the central and infinitesimal characters of the
contragredient coefficient. With the signatures of Harris and Taylor, *The
Geometry and Cohomology of Some Simple Shimura Varieties*, §I.7, Lemma I.7.1(2),
pp. 52–53 (with the sign of the Hermitian form reversed), one factor has
signature \((n-1,1)\) and the others are positive definite. This module
computes, place by place, the infinitesimal character of the product Lie
action `harrisMatrixProductLie n d R τ dτ` of `HarrisKottwitzMatrixProductLie`
for a supplied distinguished realization \(R\) and a supplied Lie
homomorphism \(d\tau\) into matrices; this Lie action is defined on the
compact-finite vectors of the tensor-product realization \(\tau\otimes R\) by
\(Y\mapsto 1\otimes R(Y_d)+d\tau(Y)\otimes 1\).

Notation: \(\mathfrak g\) is `HarrisUnitaryLieAlgebra n I`, the product over
\(I\) of copies of \(\mathfrak{gl}_n(\mathbb C)\); \(\mathfrak g_1\) is
`HarrisUnitaryLieAlgebra n Unit`; `harrisFactorLieInclusion n d` puts
\(\mathfrak g_1\) at the place \(d\) and `harrisFactorLieProjection n d` takes the
\(d\)-component; `harrisMatrixPlaceLie n I i` embeds \(\mathfrak{gl}_n(\mathbb C)\)
at the place \(i\) after reversing the order of the basis.
`HasCommonInfinitesimalCharacter ξ π` says that every central element of the
universal enveloping algebra acts by the same scalar under the two actions.

## Algebra

- `universalEnvelopingLift_algHom_comp`: for an algebra homomorphism
  \(\varphi\colon A\to B\) and a Lie homomorphism \(f\colon\mathfrak l\to A\), the
  universal enveloping lift of \(\varphi\circ f\) is \(\varphi\) composed with the
  lift of \(f\).
- `hasCommonInfinitesimalCharacter_algHom_comp`: if \(\xi\) and \(f\) have a
  common infinitesimal character, so do \(\xi\) and \(\varphi\circ f\) for every
  unital algebra homomorphism \(\varphi\) of endomorphism algebras, since
  \(\varphi(c\cdot 1)=c\cdot 1\).
- `coordinateEndAlgHom m`: the algebra homomorphism
  \(\operatorname{End}V\to\operatorname{End}(V^m)\), \(a\mapsto(f\mapsto a\circ f)\).
- `matrixTupleOperator m B` and `matrixTupleAlgHom m`: the algebra homomorphism
  \(M_m(\mathbb C)\to\operatorname{End}(V^m)\),
  \(B\mapsto\bigl(f\mapsto(i\mapsto\sum_l B_{il}f_l)\bigr)\).

## Places

- `harrisMatrixPlaceLie_apply` unfolds the place embedding.
- `harrisFactorLieInclusion_comp_harrisMatrixPlaceLie`: the place \(d\) of
  \(\mathfrak g\) is the factor inclusion of the unique place of \(\mathfrak g_1\).
- `harrisFactorLieProjection_harrisMatrixPlaceLie`: the \(d\)-component of the
  place-\(d\) embedding of \(X\) is the place embedding of \(X\) in
  \(\mathfrak g_1\); `harrisFactorLieProjection_harrisMatrixPlaceLie_of_ne`: for
  \(i\ne d\) it is \(0\).

## The product Lie action at each place

Let \(\Phi\) be the linear isomorphism `harrisMatrixProductFiniteEquiv` of the
compact-finite vectors of \(\tau\otimes R\) with \(m\)-tuples of compact-finite
vectors of \(R\).

- `harrisMatrixProductLie_comp_distinguishedPlace`: if \(d\tau\) vanishes on the
  image of `harrisFactorLieInclusion n d`, the product Lie action restricted to
  the place \(d\) is the conjugate by \(\Phi\) of the coordinatewise action of
  \(R\) restricted to the place of \(\mathfrak g_1\).
- `harrisMatrixProductLie_comp_place_of_ne`: for \(i\ne d\), the product Lie
  action restricted to the place \(i\) is the conjugate by \(\Phi\) of the matrix
  action of \(d\tau\) restricted to the place \(i\) (the term \(R(Y_d)\)
  vanishes there). It is written as an algebra homomorphism applied to
  \(\mathrm{toLin}'\circ d\tau\circ\iota_i\), where \(\mathrm{toLin}'\) is
  `Matrix.toLinAlgEquiv'`, \(M_m(\mathbb C)\cong\operatorname{End}(\mathbb C^m)\).

## Statement

`HarrisMatrixProductInfinitesimalStatement n d R τ dτ ξ` (with `[Finite I]`, for
a Lie action \(\xi\) of \(\mathfrak g\) on a complex vector space) says: if

1. \(d\tau\) vanishes on the image of `harrisFactorLieInclusion n d`,
2. \(\xi\) restricted along `harrisFactorLieInclusion n d` and the Lie action
   `R.lie` of \(R\) have a common infinitesimal character, and
3. for every place \(i\ne d\), \(\xi\) restricted to the place \(i\) and the
   action \(\mathrm{toLin}'\circ d\tau\) restricted to the place \(i\) on
   \(\mathbb C^m\) have a common infinitesimal character,

then \(\xi\) and the product Lie action have a common infinitesimal character.

`harrisMatrixProductInfinitesimal_statement` proves it. By
`hasCommonInfinitesimalCharacter_iff_harrisMatrixPlace`
(`HarrisKottwitzMatrixInfinitesimalCharacter`), it suffices to compare the
restrictions to every place. At \(d\), the forward direction of the same
theorem for \(\mathfrak g_1\) turns hypothesis 2 into a comparison at the place
of \(\mathfrak g_1\); with
`harrisFactorLieInclusion_comp_harrisMatrixPlaceLie` and
`harrisMatrixProductLie_comp_distinguishedPlace` this is transported along the
coordinatewise and conjugation algebra homomorphisms. At \(i\ne d\), hypothesis
3 is transported along \(\mathrm{toLin}'^{-1}\), the matrix action and the
conjugation by `harrisMatrixProductLie_comp_place_of_ne`.
