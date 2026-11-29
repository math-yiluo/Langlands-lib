# Product integration on compatible left quotients

Let `ι : M → G` be a continuous homomorphism and let `x ↦ t(x)` be a
continuous family of elements of `G`. Suppose `ι` identifies a closed
subgroup `A` of `M` with a closed subgroup `H` of `G`, carrying the supplied
subgroup measure to the supplied subgroup measure. The map on left cosets
`quotientProductMap` sends `(A m, x)` to `H (ι(m) t(x))`.

`quotientMeasure_eq_smul_map_product` transfers a product pushforward formula
for the ambient measure to the compatible quotient measures with the same
scalar. Its proof uses an `H`-normalizing function on `G` to express the
integral of a nonnegative measurable quotient function as an ambient
integral. After the product change of variables and Tonelli's theorem, the
Weil formula for `A` gives an inner subgroup integral of that normalizing
function. Transport to `H` makes this inner integral one. Tonelli's theorem
and the quotient pushforward then give equality of all nonnegative
measurable integrals, which determines the measure.

This is the quotient measure calculation underlying parabolic orbital
descent in Henniart–Lemaire (2011), II.4.5 (1), when the family of elements
comes from the unipotent and maximal compact factors of the Iwasawa
decomposition.
