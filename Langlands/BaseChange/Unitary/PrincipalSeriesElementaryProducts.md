# Product decompositions for elementary reflections

`IsElementaryEntry.factorsRadical` verifies `FactorsRadical` for the permutation
representative of each elementary entry reflection. Combined with
`IsElementaryEntry.radicalProduct` this gives a homeomorphism of intertwining
radicals compatible with the compact level when the inverse product reverses
the entry.

For the three additive cases, `factorsRadical_of_coordinate` applies
`stepProductEquiv` and its level criterion from `PrincipalSeriesReducedStep`.
The split and inert coordinates are matrix entries, so their integrality follows
from `mem_K_iff_integralMatrices`. At an even middle pair, the entry is skew
under conjugation. Reconstructing it by `root_coord` and applying
`root_mem_integer_iff` proves integrality over the fixed field.

For the odd middle block the proof uses `stepProductEquivOfRetraction` from
`PrincipalSeriesStepRetraction`. The map `oddRetraction` reconstructs the upper
unitriangular three by three block with the same three upper entries. If the
original matrix belongs to the compact level, these entries are integral, so
`upperThree_mem_integralMatrices` and `oddEmbedding_mem_K` give level membership
of its image. Both middle cases use `fixedParameters` from
`PrincipalSeriesFixedField` to supply the fixed field data.

`HasRadicalProduct.equiv` selects the product homeomorphism. Its application
and level lemmas express the multiplication law and the compact level test
for use in transporting the decomposition along subgroup inclusions.
