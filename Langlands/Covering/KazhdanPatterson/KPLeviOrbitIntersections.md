# Orbit intersections in a covered standard Levi

`kpLevi_conjugation_iff` transfers a Levi conjugacy condition in both
directions along the surjective projection, using that the covered
Levis are full preimages. For a minimal \(w\) carrying each source block
into one target block, `kpLeviRepresentative_conjugation` identifies the
conjugated source Levi with the covered Levi for `conjugateRoots I w`.

`kpLeviRepresentative_projection_mem` shows that the Levi projection
of the target parabolic preserves the orbit stabilizer. On the base
this projection keeps the target diagonal blocks, whose entries are
unchanged by removing the target radical factor. The covered
parabolic membership test depends only on these projected matrix
entries. In the block-preserving case, testing membership after
inverse conjugation identifies the target intersection with the
parabolic for `conjugateRoots I w` inside \(\widetilde M_J\).

The radical inclusions use `conj_mem_kpStandardUnipotent` to turn
linear entry conditions into inclusions of the canonically split
subgroups. In the block-preserving case, inverse conjugation sends
the target radical in the stabilizer and the radical of the target
intersection parabolic into the source radical. For any minimal
representative, forward conjugation sends the radical for
`vanishingRoots I J w` inside the source Levi into the target
radical. The linear conditions are proved in
[Minimal permutations and standard Levi intersections](KPLeviWeylIntersections.md).
