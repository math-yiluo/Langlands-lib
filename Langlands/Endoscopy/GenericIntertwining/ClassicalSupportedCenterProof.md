# Elimination on the support of a split central cocharacter

`classicalSupportedCenter` proves `ClassicalSupportedCenterStatement`. This refinement of the central scalar test is used in the p-adic full even orthogonal case of AGIKMS v3, Appendix A.6, Lemma A.6.1 and §1.7. The archimedean treatment is separate.

`CentralBlocks.generate_supported` tests membership of a split central cocharacter in an additive subgroup of the split centre. The proof inducts on the number of nonzero coordinates. At an active index the coordinate restriction differs from its negative, as witnessed by the cocharacter itself. Hence the corresponding signed block has entry one there. Subtracting the integral multiple specified by that coordinate kills the entry. Each zero coordinate stays zero because its restriction cannot equal either sign of the active restriction. The induction hypothesis therefore uses a subset of the original tests.

For a fixed field unit, the split cocharacters acting by the prescribed scalar form an additive subgroup. Closure under addition uses `CentralBlocks.eval_add`, and closure under negation follows by applying the representation to the product with the inverse. Faithfulness of the frame identifies the given matrix representatives of the active blocks with their evaluations. Applying the membership test gives the asserted scalar action.
