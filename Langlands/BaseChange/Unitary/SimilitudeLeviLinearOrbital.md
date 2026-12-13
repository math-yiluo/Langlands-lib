# Spherical orbital evaluation in a leading field chart

`OrbitalMeasuresAt.FieldOrbit` uses the ordinary twist and integral-subgroup
normalization over a nonarchimedean local field. For a regular semisimple
point, `nonempty_fieldOrbit` takes the ordinary part of
`orbitalMeasureExistence` for a supplied cyclic étale algebra. Compatibility
makes the quotient measure finite on compact sets. The closed orbit embedding
`isClosedEmbedding_glOrbit` then gives integrability of Schwartz–Bruhat tests.

`OrbitalMeasuresAt.sphericalOrbital` is the complex linear functional obtained
by evaluating such an orbital integral on spherical tests of rank $r+1$.
`suppliedSphericalTest` provides the required Schwartz–Bruhat function in the
given field topology. Additivity follows by integrating the pointwise sum,
using integrability of each summand. Scalar multiplication commutes with the
integral as well.

`sphericalOrbital_transferred_eq_zero` evaluates this functional at a
transferred leading double coset. If the point is outside the norm set of
the cyclic coefficient algebra, the value vanishes by the first clause of
`areConcordant_transferredLeadingTest`.
