# Testing quasicuspidality on maximal Jacquet modules

This module derives a maximal-parabolic test from the definition of
`IsKPQuasicuspidal`. It works with a central cocycle with coefficients in the
$n$th roots of unity and the specified local splitting data over a nonarchimedean
local field with $n$ nonzero in the field.

For a proper standard parabolic, the block shape has at least two blocks.
Retaining only its first cut gives a coarser shape with exactly two blocks by
`Aubert.ActualCutComplex.length_eq_cuts_card_add_one`. Comparing the block sizes
identifies this shape with `ofPair l (r - l)` for $0<l<r$. Inclusion of cut sets
implies inclusion of the corresponding linear unipotent radicals. On the cover,
restricting the splitting of the larger radical gives a splitting of the smaller
one. Uniqueness identifies this with its canonical splitting, so the inclusion
also holds for the lifted radicals.

`subsingleton_kpNormalizedJacquet_iff` uses `Jacquet.Localization.trivialEquiv`
to compare the underlying space of the normalized Jacquet module with ordinary
coinvariants. It follows that quasicuspidality forces every proper Jacquet module
to vanish. For the converse, `isKPQuasicuspidal_of_subsingleton_ofPair` uses the
two-block coarsening above. If the coinvariants for its radical vanish, their
kernel is the whole space. The kernel for the larger radical contains this one,
so its coinvariants vanish too. This proves the test used in the cuspidality
criterion of Zou, *Local metaplectic correspondence and applications*,
Proposition 3.16 (1).
