# Comparing the two weighted sums

`modifiedProduct` proves `ModifiedProductStatement` in two steps.

First apply `realLeviCorrection` to the face defined by the zero vector.
Its Levi roots are all the roots, giving the family property on the full
root set for both corrections and for their coefficient difference with
an arbitrary base. For the latter, `realCorrectionComparison` gives joint
smoothness on chambers with the residual base. The spectral limit exists
for each such family by `primeExtension`, so the smooth interpolation of
`smooth_dPrime_zero` gives smoothness of its prime value in the height
variable. Equality of the chamber entries on regular heights gives equality
of the restricted entries and hence of the prime sums and their spectral
limits. Continuity of the residual value now gives the required limit in
height.

Second use `correctionProduct` to write the modified sum as a spectral
product. The exact factorization from `realCorrectionComparison` permits
regrouping it as the product of Arthur's corrected family with the
comparison family. Apply `realProduct` to this product. Each restricted
Arthur product expands by the second part of `correctionProduct` inside the
corresponding face. This proves the asserted identity for each height.
