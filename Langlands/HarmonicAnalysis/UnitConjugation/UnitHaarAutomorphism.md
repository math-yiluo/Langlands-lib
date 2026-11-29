# Haar modulus of a linear automorphism on units

Let `A` be a finite-dimensional algebra with its module topology over a
nonarchimedean local field `F`. Suppose a continuous group automorphism
`α : Aˣ ≃ₜ* Aˣ` agrees in unit value coordinates with the linear equivalence
`E : A ≃ₗ[F] A`. With the Borel structures and local compactness in the theorem,
`mulEquivHaarChar_units_eq_det` proves
`mulEquivHaarChar α = distribHaarChar F (LinearEquiv.det E)`. Here the Haar
character of `α` is the factor by which `α` multiplies the measure of sets.

The unit value map is an open embedding by
`BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal`. The Library's
`unitHaarDensity` applies to additive Haar measure `μ` on `A` and constructs
group Haar measure `η` by weighting the pullback of `μ` by a locally constant
function `w`. Its value at the identity is one. Choose a compact neighborhood
`K` of the identity on which both `w` and `w ∘ α` are one. The `η`-measures of
`K` and `α '' K` equal the `μ`-measures of their images in `A`. The latter
images are related by `E`, so `map_linearEquiv_addHaar` supplies the ratio
`distribHaarChar F (LinearEquiv.det E)`. The same ratio for `η` is
`mulEquivHaarChar α`. Cancelling the positive finite mass of `K` proves
the comparison.

The argument derives the determinant formula for the group Haar character from
the additive unit chart of `UnitHaarDensity` and the linear change of variables
in `LinearHaarScaling`. In particular it applies to the associative centralizer
of a nilpotent element, with its induced module topology.
