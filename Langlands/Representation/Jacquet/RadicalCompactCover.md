# The compact pro-p cover of a rational unipotent radical

Let `F` be a nonarchimedean local field, with residue characteristic
`p = ringChar 𝓀[F]`. In `Jacquet.compactCover_radical`, take a connected
reductive group `G` over `F`, a parabolic inclusion `p₀ : P ⟶ G` and a
represented ground-field unipotent radical `r : U ⟶ P`. Put

\[
N = \operatorname{im}(U(F) \xrightarrow{r} P(F) \xrightarrow{p_0} G(F)).
\]

The Lean subgroup is `(rationalPoints.map (r ≫ p₀)).range`. Its ambient
topology is `rationalPointTopology F G.X`. All the compact subgroups of
`G(F)` inside `N`, indexed by `CompactSubgroupIn N`, form a directed cover
of `N`, and every member satisfies `Cohomology.IsProPSubgroup p` in its
subspace topology. Both characteristics of `F` are allowed.

This geometric input to the coinvariant criterion is derived from two
rational-point results. `compactCover_of_isUnipotent` works for any closed
immersion of a unipotent group locally of finite type into an affine group.
`GroupScheme.exists_isCompact_subgroup_superset_range_of_isUnipotent`
gives compact containment in the range. Apply
`isDirectedCover_compactSubgroupIn` to obtain the cover. Apply
`GroupScheme.isProPSubgroup_of_isCompact_le_range_of_isUnipotent` to each
member using its compactness and inclusion in the range. For the radical,
compose the two closed immersions, use smoothness of `U` for local finite
type and use affineness from connected reductivity.

The application is the setup of Henniart–Vignéras, *Representations of a
reductive p-adic group in characteristic distinct from p*, §4, pp. 14–15,
especially the paragraph on the unnormalized parabolic functors on p. 15
(`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`).
The cover is an internal construction for that application. Its proof uses
no representation or coefficient field.
