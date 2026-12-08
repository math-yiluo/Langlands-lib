# Cuspidal Jacquet words for different block ranks

`HasKPRefinedJacquetWord B R A letter` prescribes a rank-tagged weak
equivalence class of irreducible genuine representations on each subblock
of a refinement `R` of `B`. It compares each prescribed letter with the
corresponding factor in every metaplectic tensor presentation by
irreducible factors of an object that receives a nonzero morphism from the
refined Jacquet module of `A`.

`isWordInterleaving_of_refinedJacquetConjugate` assumes comparison maps
with trivial cochains for every positive-rank block shape. It takes
metaplectic tensors of irreducible factors on `B` and `C` and a conjugate
quasicuspidal Jacquet quotient of `A` supplied by
`HasKPRefinedJacquetConjugate`. For each factor of `A`, its weak cuspidal
support has the constant positive rank prescribed by the sizes in its
row of `R`. If `A` satisfies `HasKPRefinedJacquetWord B R A letter`, the
word of weak factor classes of the tensor on `C` is an interleaving of the
rows of `letter` in their given orders.

Relative adjunction turns the Jacquet map into a nonzero map into relative
induction. `eq_refinement_of_refinedCoveredInduction` identifies the refinement
in the conjugacy witness with `R`. Decomposing the quotient as a metaplectic
tensor product now lets the prescribed word identify its weak factor classes.
Conjugacy identifies these classes with the factors on `C` via the block map.
The inverse block map preserves the order of the subblocks within each coarse
block by minimality of the inverse representative. This gives the shuffle
required by `IsWordInterleaving.of_shuffle`.

The construction implements the geometric lemma step of the uniqueness
argument in Mínguez–Sécherre, *Représentations banales de GL_m(D)*,
§§5.5–5.6, pp. 692–693 (`minguez-secherre-2013-representations-banales`,
SHA-256 `ac7fed4c7c0ae8dab1508a8782169ec277cfb0563857174f3e6239d2fe9467c3`).
Kaplan–Lapid–Zou refer to that argument after Theorem 7.5, p. 1084
(`kaplan-lapid-zou-2023-classification`,
SHA-256 `5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).
