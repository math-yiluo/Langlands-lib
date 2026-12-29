# Rational parabolics of the common faces and their descent sections

The construction realizes the root lists of `ChamberEmbedding.fan` over one local field. It uses the good characteristic and rank bounds, invariant metrics and the position hypotheses at the two bases.

## Realizing a point

Use `chartHeightStatement` to take the whole group as a parabolic. Inside it `faceRootParabolic` of `FacetFaceParabolic` constructs the parabolic of a point in the Levi flat, and `RootParabolic.nonempty_parabolic` of `FacetWeightSplitProof` supplies all the local data. The two root lists are the zero and nonnegative absolute roots, since the outside list of the whole group is empty. Taking the set difference gives exactly the positive root vectors by `Transport.posSet_rootVectors`. This works also when no root is positive.

`ambient_parabolic` applies the construction at the chosen point of the ambient flat. `centralizer_parabolic` uses its preimage with the same real cocharacter. The second pair of lists is the first pair intersected with the centralizer roots. The positive vectors are the partner roots by `partnerRoots_posSet`.

## Realizing the section

Starting with this centralizer parabolic, apply the same face construction inside its Levi at `sectionPoint`. The identity `rootVectors_faceRoots_diff` describes the new positive set as the union of the old face with the positive Levi roots. By `faceData_chamberEquiv` the Levi roots are exactly the root vectors of the old Levi list. Embedding the union therefore gives the fixed face and the descent section by `leviRoots_map`, `posSet_map` and the defining property of the representative.

For `exists_refinement`, use the chamber dictionary and face data of the new rational parabolic. `FaceChambers.exists_embedded` carries this dictionary to the padded flat. `FaceChambers.exists_refined` then removes the fixed face, giving the dictionary inside its Levi. Restoring the fixed face recovers the embedded chamber, so `heights_map` and `Inherited.chamberHeights_apply` give the required height identity. The construction provides these data for all indices and in particular for the nonzero coefficients in `LeadingFan.Charts`.
