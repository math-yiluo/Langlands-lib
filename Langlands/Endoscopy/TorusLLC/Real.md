# The normalized real correspondence

`realFamily` packages the homomorphisms `realCorrespondence T hT` for all
real tori with the reciprocity convention of `realReciprocity`. On the
real Weil group this sends a complex unit \(u\) to \(u\bar u\) and \(j\)
to \(-1\). On the complex Weil subgroup the map to complex units is the
identity under the chosen identification of the algebraic closure.

The construction in `RealDescent` descends the product of the sign
character at \(j\) and the norm character from the complex restriction.
`RealOrdinary` verifies the ordinary correspondence, including
surjectivity, the criterion for equal images and the equivalence of
boundedness with unitarity. `realCorrespondence_normalized` combines
`real_isNaturalCorrespondence` with the restriction and identity
embedding formula `real_isInducedNormalized`. The abelianization result
`realReciprocity_abelianization` then makes `normalized_real_eq` applicable
to any other normalized family.

For fundamental group parameters, `realTorusLaw` is the `MW.TorusLaw`
of `realFamily`. `realTorusLaw_assign` computes its value by passing to
the cocharacter cocycle and the affine point. For inverse reciprocity
use `oppositeRealTorusLaw`, obtained from `realFamily.opposite`.
`oppositeRealTorusLaw_assign` identifies its value with the reciprocal
of the first character value. The induced formula in fundamental group
coordinates is `NormalizedFamily.law_induced` for the respective family.
