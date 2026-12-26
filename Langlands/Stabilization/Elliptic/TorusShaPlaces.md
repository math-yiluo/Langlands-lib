# The decomposition groups of the standard places of a Galois subfield

The module `Langlands.Stabilization.Elliptic.TorusShaPlaces` fixes the places used in the image
computation of [TorusShaImage](TorusShaImage.md) for a finite Galois subextension $K$ of
$\bar F/F$: `wf K v` and `wi K w` are the places of $K$ given by the standard place embeddings
`PlaceEmbeddings.standard F` at the finite place $v$ and the infinite place $w$ of $F$, and
`comap_wi` says that `wi K w` lies over $w$.

`blockSubgroup_inl` and `blockSubgroup_inr_real` identify the block subgroups of
`IdeleTensorSupport` with the decomposition subgroups `KerOneFiniteLevel.decomp K` of the standard
embedding at the finite and at the real places. `blockSubgroup_inr_eq_bot` and
`blockSubgroup_inr_complex` show that the block subgroup is trivial at an infinite place whose
standard place above is unramified, in particular at the complex places.

`exists_lift_inr` supplies the hypothesis `hinf` of `TorusShaImage.range_map_eq`: assuming
`RealFundamentalClassStatement`, the restriction of the fundamental class to the block subgroup of
every infinite place lifts to the idèles (trivially when the block subgroup is trivial, and by
`TorusShaLift.exists_lift_real` at the real places). `range_cores_congr`, `range_cores_bot`,
`range_le_coresRange` and `iSup_range_cores_eq` show that the corestrictions from the block
subgroups and from the decomposition subgroups of the standard embedding span the same subgroup
of first homology.
