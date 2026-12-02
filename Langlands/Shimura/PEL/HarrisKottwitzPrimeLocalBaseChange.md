# Pullback of prime-local Harris tuples

Kottwitz, *Points on some Shimura varieties over finite fields*, §5, p. 390, uses
pullback of abelian schemes, polarizations and the order action to define the
contravariant moduli functor on locally noetherian schemes. The Lie determinant
uses the same order basis after pullback. This module constructs these operations
for the localized morphisms of `HarrisKottwitzPrimeLocalTuple`.

## Localized maps and pullback of the tuple

For `b : T ⟶ S`, `DualWitness.pullbackPMap` applies localized base change to the
homomorphism into the dual and postcomposes with the canonical isomorphism to
the pulled-back dual. On pure tensors it is the ordinary pullback of a
dual-valued homomorphism multiplied by the same prime-local scalar. Tensor
induction extends ordinary duality naturality and the identity and composition
comparisons to these maps.

The actual polarization in a numerator presentation pulls back to an actual
polarization with the same denominator. Its degree at a point of the new dual
is the degree at the image point on the old dual by the Cartesian rank formula.
The map in the localized category stays invertible because it is the pullback of
an isomorphism followed by the dual comparison. On each affine open of the
noetherian test base, the fixed Poincaré diagonal bundle is ample on the geometric
fibres. Fibrewise ampleness gives an ample bundle on that restriction, and
properness gives a closed projective embedding by sections.

## Lie determinant and coherence

`lieMapP_baseChange` extends ordinary Lie base-change naturality by tensor
induction. A prime-local scalar acts through the structure ring, so its actions
on the two Lie modules are identified by the pullback of scalars. To prove
`determinantCondition_baseChange`, pull back the polynomial on each chart of
the original Lie module. On intersections with an arbitrary test chart, both
polynomials compute the determinant of the same endomorphisms in two bases.
Equality of the restricted coefficients gives equality on the entire test chart
by the structure-sheaf separation axiom.

`pullbackOver` uses the ordinary abelian scheme pullback, the localized dual map
and the pulled-back order action. The order action's rational extension equals
the pullback of the original rational extension by uniqueness on the order
basis. Pullbacks of prime-to-`p` isomorphisms preserve the polarization scalar.
`pullbackIdIso` and `pullbackCompIso` use the canonical abelian scheme
comparisons and scalar one. The term `pullbackCompIso` points from direct to
successive pullback.
