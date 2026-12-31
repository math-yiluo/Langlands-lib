# Relative weights on a common regular set

`faceGallery` proves `FaceGalleryStatement` from block regularity, adjacent transport and change of parabolic. This is an internal consequence of the fixed-space and wall comparison results. It compares relative weights at a prescribed level.

## Compressing the test

For a given chamber system choose a block at the prescribed subgroup and retain its open dense set. Use `twistedInduction` to realize all twists in the same compact picture. The identification at zero is the identity by uniqueness of restriction to the compact. Bi-invariance puts the integrated action in the subgroup's fixed space. The subgroup lies inside the compact, where the action is independent of the twist. Thus the image lies in the range of the block inclusion $i$. Composing with a linear left inverse gives a factorization for every parameter. Uniqueness of restriction and induction makes it valid for every realization as required by `Compression`.

By `PolynomialIntegration.polynomial` the integrated action on this test is a finite phase sum. The linear operation $T\mapsto i^{\mathrm{left}}T i$ can be applied to each coefficient. The coefficient operators need not have image in the block. For the sum, the factorization and the left inverse property identify this compression with `testOp`. Now `faceLaurent` gives continuity of every relative weight on the block's regular set.

## From one wall to all bases

For two adjacent systems at this same level, adjacent transport supplies a dense subset of the intersection of their regular sets. The intertwining identity applies to the two factorizations just constructed. At each point in that subset, `faceTransport` gives equality of the two relative weights. Their continuity on the intersection extends equality throughout it by `Set.EqOn.of_subset_closure`.

Choose one system for each base using the existence part of change of parabolic, with the original system at its own base. The common compact is unchanged, so every choice permits the same level. Intersect the finitely many open dense regular sets. At any point of the intersection, fix a face and assign each base its relative value as a constant function of displacement. The adjacent equalities make this a scalar family. The lemma `RationalChambers.constant_of_adjacent` in [ChangeParabolicReductionProof](ChangeParabolicReductionProof.md) applies `family_eq_of_protected_signs` at zero with no protected roots to prove constancy across chambers. All faces use the same systems and the same compressions. Only the open dense regular sets were intersected, and each wall's auxiliary dense subset was used separately.
