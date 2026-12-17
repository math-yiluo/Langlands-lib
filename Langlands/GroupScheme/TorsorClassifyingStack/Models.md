# Representability from affine fppf models on a covering sieve

`FppfTorsor.DescentModel.exists_representation` concerns a sheaf $F$ of
sets on the big fppf site of a scheme $B$. Assume that for each arrow
$q:U\to B$ belonging to a covering sieve, the restriction of $F$ is
represented by a scheme over $U$ whose structure morphism is affine, flat,
locally of finite presentation and surjective. A `Model` records these data.
The conclusion gives a representing scheme over $B$ with a flat, locally
finitely presented, surjective structure morphism.

The proof combines the Library's finite-cover representability and Zariski
gluing results. The lemma `affineBase` extracts an fppf cover inside the
sieve when $B$ is affine. Its maps are open since they are flat and locally
of finite presentation. Quasi-compactness then gives a finite refinement by
affines using `QuasiCompactCover.exists_hom`. The refined arrows still
belong to the sieve. Their models are affine schemes by affineness of the
structure maps, so `exists_quasiAffine_representation_of_finite_cover` in
`Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityCover` applies.

For general $B$, restrict to its affine open cover and pull the sieve back
to each member. `restrict` uses the composition isomorphism for `Over.map`
to identify the two restrictions of the presheaf. Apply `affineBase` there,
then `LocalRepresentation.exists_representation` to glue the local
representations. Finally `property` uses `localRepresentativeIso` to
identify the pullback of the resulting scheme with each given model.
`FppfLocal.of_fppfTopology_sieve` descends flatness, local finite presentation
and surjectivity separately.
