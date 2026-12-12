# Quotient measures on translated regular similitude fibres

`SimilitudeRegularFibreChoices.translate_ordinaryQuotient` and
`SimilitudeRegularFibreChoices.translate_twistedQuotient` compare compatible
quotient measures at corresponding representatives of the original and
translated fibres when the stabilizer subgroup stays the same.

The reference measure is pushed forward along the equality of the base
centralizers. At each representative the old and new frames have identical
matrix projections, so transporting the old stabilizer measure or mapping the
new reference measure into the new stabilizer gives the same measure. The
Weil compatibility formula is preserved by transport along equality of
subgroups. Uniqueness for the common stabilizer measure and ambient Haar
measure identifies the two quotient measures.

This is the measure comparison for the fibres constructed in
`SimilitudeRegularFibreTranslationChoices`. It combines their fixed frames
with the uniqueness theorem in `QuotientCompatibleScaling`.
