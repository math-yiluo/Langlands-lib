# Entire presentations for the Arthur factors of the flag diagram

`Mixed.ScalarRatio.frame` supplies the factor presentations used for the
two paths in AGIKMS, Theorem 6.5.1 (v3, p. 114). This is a derived
analytic observation about the normalizer of `ArthurNormalizingFactor`
(Arthur (2.3.3)) with the classical weight data of `ClassicalWeightData`.
The argument uses the same detection of exponents as
`PadicSourceGalleryProof` and keeps the entire functions that define the
exceptional loci.

Take a frame with a continuous Weil–Deligne pair at each weight and a
system of block characters indexed by the two sets of mixed coordinates.
Assume that the chamber distance satisfies `ChamberDistance` and that
each nonzero restricted coroot is nonzero on at least one block character.
For any subset of the parabolics with this Levi and each ordered pair in
the subset, the Arthur factor is a quotient of two entire functions on the
full mixed parameter space wherever both functions are nonzero. Each
function has a nonzero value somewhere. The assertion leaves the values
on their zero sets unspecified.

The construction first gives `ScalarRatio` operations for entire functions
with a nonzero value, inversion, multiplication and finite products. The
two nonvanishing sets in each multiplication have dense open intersection
by analytic uniqueness. For a surjective entire exponent, the denominator
of `spectralReciprocal` still has a nonzero value after composition. This
applies also after adding one to the exponent. The epsilon factors at the
exponent and its translate by one half are entire and unit valued. Combining
these four presentations gives `ScalarRatio.rankOne`.

For `ScalarRatio.block`, one coordinate with nonzero coefficient suffices
to realize every complex number as an exponent. In each separating Levi,
positivity gives a split central cocharacter on which the restricted
coroot is nonzero, so the detection hypothesis supplies that coordinate.
Finally `separatingLevis_finite` converts the outer product to a finite
product. The argument requires no identification of the pairs with a
particular parameter and proves no regularity at the marked point.
