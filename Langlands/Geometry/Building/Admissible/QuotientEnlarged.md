# Enlarged admissible maps for quotient homomorphisms

The chart comparison uses the common root annihilator in the real cocharacter space. By
`relativeSplitCentralDirections`, this subspace is the image of the cocharacter space of an
actual split component. A faithfully flat group homomorphism sends that central subgroup
into the center of the target. Inner conjugations do not change centrality. Every target
root therefore vanishes on the image of the split component, which proves
`IsChartTorusMap.map_mem_rootAnnihilator_of_isQuotientHom`.

This describes the central directions in the enlarged-building part of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition 14.1.1, printed pp. 493–494.

The central coordinate of a chart translation is evaluation against the restriction of a
rational character. Invariance of these characters under conjugation makes that coordinate
compatible with `centralFactorMap f`. `IsChartTorusMap.enlargedTranslation_snd` gives this identity, and `centralFactorMap_smul` gives equivariance. The identity and the corresponding reduced chart
formula prove `IsAdmissibleMap.prod_centralFactorMap`.

The map `enlargedTranslation` is surjective. A representative of the reduced translation
is chosen in the real cocharacter space. The discrepancy in the central coordinate is
realized by a cocharacter vector from the split component, using the character restriction
comparison. This correction has zero reduced coordinate.

For `IsAdmissibleEnlargedMap.exists_reduced_centralTranslate`, a central displacement in a
source chart is represented by a vector in the root annihilator. Its image has zero reduced
translation, so the first coordinate of the map descends to an admissible map of reduced
buildings. The enlarged map on the base chart differs from the product map by a constant
central translation. Equivariance transports the formula to all points because central
translations commute with the target group action.
