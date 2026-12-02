# A common finite free model for compactly supported cohomology

`HasCommonCompactCohomologyModel` is an internal comparison condition for the two
compactly supported cohomology theories in `EulerPoincare`. It asks for one strictly
bounded cochain complex of finite free modules over a commutative ring,
with ring maps to the field of étale coefficients and to the algebraic closure of
the ℓ-adic field. The étale input is an arbitrary sheaf of modules over a field Λ,
and the ℓ-adic input is a bounded constructible complex. Both inputs are on a
separated finite-type scheme over a finite field with ℓ invertible on the base.
In each degree, the condition equates the `Module.finrank` of the cohomology of
each scalar extension with the value used by the corresponding Euler characteristic
in `EulerPoincare`. `Module.finrank` is the ordinary dimension for finite-dimensional
cohomology and is zero for infinite-dimensional cohomology.

`compactEulerCharacteristic_eq_of_common_model` substitutes these `Module.finrank`
equalities in the two signed sums. Strict
boundedness confines the term rank support of the integral complex to a finite
interval. The equality then follows from `homologyEulerChar_extendScalars_eq`,
since each scalar extension has the same alternating sum of term ranks.
