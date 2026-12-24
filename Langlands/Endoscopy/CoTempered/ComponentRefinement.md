# Subgroup criteria for a stable refinement

These internal lemmas express part of `CellData.AtFace` in terms of the
ambient groups used for the geometric lemma. Their application is the
single-piece component comparison in the setting of AGIKMS Appendix B.

`sourceIntersection` consists of the inducing subgroup elements whose
conjugates by the representative lie in the target radical.
`StableCell.radicalMap_range` identifies the range of the projected
intersection in the compact comparison with the image of this ordinary
intersection under the source projection. The proof uses the kernel
criterion for the target Levi projection, then conjugates in each
direction. Given a section of the source projection, if projecting and
lifting preserves the intersection, `radicalMap_range_of_section` computes
the same image as the inverse image along the section.

`CellData.Refines` asks that the refined subgroup be in the target
parabolic, contain its radical and the parabolic orbit stabilizer, and
intersect the target Levi in the Levi orbit stabilizer. `refines_of_product`
proves these conditions from the product of the Levi stabilizer with the
target radical, provided Levi projection preserves the stabilizer. The
Levi intersection follows by applying the projection to a product.

Under these conditions `Refines.mem` tests membership by the Levi
projection since the discrepancy belongs to the radical.
`Refines.compact` deduces compactness of the Levi quotient from
compactness of the ambient refined quotient, closedness of the target
parabolic and continuity of projection. `Refines.cell` builds the stable
cell given the stable face, invariant inducing subgroup, invariant
inverse left coset and the specified topological hypotheses.
