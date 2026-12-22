# Restrictions of the retained local families

This is a derived comparison for the standard identity of Halleck-Dubé,
Definition 16.5 and Theorem 16.6 (p. 152). It supplies the retained
restrictions in the splitting and cancellation of Lemmas 16.14–16.15
(pp. 154–155).

`InducedBlocks.KeptModel` presents a retained block by a standard local
Lie family with trivial character, evaluated at the restriction of the
given parameter. For a Levi cut `A` in this row, `Matches` requires a
cocharacter defining the face, a `FaceIso` to the model at the smaller
node, and agreement of the unprojected height ranges. The direction
can be chosen separately for each cut.

`InducedDatum.relative_nodeAt` identifies the relative subspaces in the
same Euclidean frame. Pushing the base roots to the common torus gives
`S` on both sides. Pushing the roots of `A` gives exactly the roots of
the smaller node, so the orthogonal complements agree as well.
`KeptModel.value` now follows from `FaceIso.value`, independence of the
face direction and evaluation of the local block at the top.

`InducedBlockFamily.compatible_of_matched` needs these geometric matches
and equality of the removed values only for proper cuts. The top cut
returns the same node and admitting Levi. Finally `PeelBlocks.models`
uses the prescribed local families at the top and the supplied lower
families elsewhere. `PeelBlocks.equation_of_matched` applies the
comparison and peeling, assuming standard normalization of those
families, the matches and removed restrictions, the comparisons for the
whole and removed sets of places, and nonvanishing at the removed bottom.
