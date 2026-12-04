# Involution and descent for the geometric local matrix chart

`GeometricChart.coordinatesOver` composes the geometric chart with the
change of coefficients along an embedding of a coefficient field into the
closure. `coordinatesOver_injective` shows that it is injective.

`coordinatesOver_involution` shows that the chart carries the second-kind
involution to transposition with index reversal at the conjugate CM
embedding. On base tensors this follows from the completed matrix charts,
which the geometric chart extends. The two maps on the conjugate completion
agree on the number field and on the base completion, which together
generate that completion as an algebra. Linearity then gives the formula on
tensors with any coefficient field inside the chosen closure.

`galoisCMEmbeddingPerm` lets an automorphism of the closure act on complex
labels by postcomposing the corresponding `p`-adic embeddings. At geometric
Frobenius it is `frobeniusPerm` (`galoisCMEmbeddingPerm_frobenius`).
`coordinates_galois` shows that coefficient transport is semilinear for
this action on labels.

`GeometricChart.embeddingOrbit_of_fixes_extension` shows that an
automorphism fixing an unramified coefficient extension `X` of degree `r`
moves each label within its orbit under the `r`th power of `frobeniusPerm`.
Density of the local Weil group gives a Weil element with the same
restriction to the compositum of that extension and the labelled
completion. Both fields are unramified, so inertia fixes them and the Weil
element acts on each of them as the same power `d` of geometric Frobenius.
On the extension this power fixes every element, and the inverse of the
supplied Frobenius has order `r`, so `r` divides `d`.
Conversely, the `r`th power of geometric Frobenius fixes the image of the
extension (`FrobeniusExtension.geometricFrobenius_pow_fixes`).
`GeometricChart.coordinatesOver_frobenius` shows that, for a tensor over the
extension, the coordinates at the label `frobeniusPerm^r i` are the images
of the coordinates at `i` under this power.

`GeometricChart.exists_coordinatesOver_eq` is the descent statement. Take a
tuple of geometric matrices whose entries lie in the base field and that is
constant on the orbits of the `r`th power of `frobeniusPerm`. Then the tuple
is the image of a tensor over the extension. Its preimage under the
geometric chart is fixed coefficient by coefficient in a scalar-extended
rational basis, and the fixed-field theorem descends those coefficients to
the extension. `FrobeniusExtension.mem_integers_iff` identifies the
extension integers with the scalars whose images are integral in the closure.

The calculation uses the unramified local model of Kottwitz (1984), §2, and
the ordinary similitude coordinates of `KottwitzLocalTestDatum`.

`GeometricChart.placeEmbedding_completionMap` gives base-scalar compatibility of each place embedding at positive rank.
