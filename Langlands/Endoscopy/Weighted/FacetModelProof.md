# Common full compact fixer reductions at all fixed positions

In `Langlands.Endoscopy.Weighted.FacetModelProof`, `Facet.commonModel` proves
`Facet.CommonModelStatement` from `FacetModel`. Two charts normalized by
the same words and realizing the same transport have a common model at
each fixed position under the stated rank and characteristic bounds.
The two full fixers admit reductions onto the same finite group acting on
the common grades. The grading, nilpotent support on both charts and the
conditional split comparison are required when all the root values have
denominators prime to the residue characteristic.

## Reductions at tame root values

The theorem `tameCommonModel` in `FacetTameModelAssembly` provides a
common model at every such position. The lemma
`TameCommonModelStatement.tameReduction` extracts the data required
by `TameReductionStatement`. Fullness identifies each compact subgroup
with the corresponding fixer, so `Compact.Full.reduction` from
`FacetPairedReduction` gives reductions on the fixers themselves.
The grading of the model supplies the split comparison and both
nilpotent-support conclusions. Reduction of a lattice element to the
common grade is its leading term equipped with a proof of membership
in that grade. Proof irrelevance therefore turns each support conclusion
into the corresponding `NilpotentLeading` assertion.

## A common finite group at every position

The proof applies `commonReduction_of_tameModel_nonTameImage` from
`FacetPairedReduction`. At tame positions, surjectivity onto the common
residual group matches the action of each fixer element by that of an
element of the other fixer. At the other positions, `nonTameImage` from
`FacetNonTameImageProof` gives matching directly. We use it once in each
direction, interchanging the two field universes in the second application.

As in `commonReduction_of_pieces` of `FacetModelImage`, the two inclusions
identify the images of the full fixers in the product of permutation
groups of the grades. Compactness and openness of the kernel make this
common image finite. The action on each grade respects addition, and
the two maps onto this image give the required reductions.

## The compact model

Finally `commonModel_of_pieces` from `FacetModelPieces` uses `fixedGrade`
and `liftGradeStatement` on each chart to identify the range of every
leading-term map with its grade. `fullFixerTopology` gives openness and
compactness on both sides. At tame positions the construction uses the
reductions carrying the grading, retaining both support conclusions and
the split comparison. Elsewhere it uses the common image reductions,
and the hypothesis of the grading clause is false.
