# Split rank of special fibres of smooth models over a local field

The module `Langlands.GroupScheme.IntegralModel.LocalFieldSplitRank` compares the
split rank of the special fibre of a smooth integral model over the valuation
ring of a nonarchimedean local field with the split rank of the generic group.
It is an internal derived result: it specializes the Henselian comparison
`splitRank_residue_le` of `Langlands.GroupScheme.Torus.HenselianSplitRank` to
`LocalFieldIntegralModel` (module `Langlands.GroupScheme.IntegralModel.LocalField`)
and makes no claim beyond the Library results it uses.

Throughout, `F : Type u` is a field with `ValuativeRel F`, `TopologicalSpace F`
and `IsNonarchimedeanLocalField F`, `G` is a group scheme over `Spec F`, and
`M : LocalFieldIntegralModel F G` is an affine flat finite-type group scheme over
`𝒪[F]` with its identification `M.genericIso` of the generic fibre with `G`.
The special fibre `M.specialFibre` is the base change of `M.group` along the
residue map `𝒪[F] → 𝓀[F]`, where `𝓀[F]` is `IsLocalRing.ResidueField 𝒪[F]`.

## Statements

- `LocalFieldIntegralModel.splitRank_specialFibre_le`: if `M.IsSmooth`, then
  `splitRank M.specialFibre ≤ splitRank G`.
- `LocalFieldIntegralModel.splitRank_quotient_le`: if `M.IsSmooth`, `n : N ⟶
  M.specialFibre` is a closed subgroup (`IsClosedSubgroup n`) with `N` smooth,
  connected (`ConnectedSpace N.X.left`) and unipotent (`IsUnipotent N`), and
  `q : M.specialFibre ⟶ Q` is an fppf quotient by the range of `n`
  (`RelativeRoot.IsFppfQuotient (SubgroupFunctor.range n) q`) with `Q` affine and
  locally of finite type over `𝓀[F]`, then `splitRank Q ≤ splitRank G`.

The second statement covers the passage from the special fibre to a quotient by
a smooth connected unipotent subgroup, such as the maximal reductive quotient of
the connected special fibre when it is represented in this form.

## Proofs

`splitRank_specialFibre_le`. The valuation ring `𝒪[F]` is a Henselian local
ring (`Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer`) and the
residue map is surjective (`IsLocalRing.residue_surjective`). The structure
morphism of `M.group` is affine by the definition of an integral model and
smooth by `M.IsSmooth`. So `splitRank_residue_le`, with residue field `𝓀[F]`
and field `F`, bounds the split rank of the base change of `M.group` to `𝓀[F]`
by the split rank of its base change to `F`. The algebra map of the residue
field is the residue map (`IsLocalRing.ResidueField.algebraMap_eq`), so the first
base change is `M.specialFibre`. The second is isomorphic to `G` by
`M.genericIso`, and `splitRank_eq_of_iso` gives equal split ranks.

`splitRank_quotient_le`. The residue field `𝓀[F]` is finite, hence perfect
(`PerfectField.ofFinite`). The special fibre is affine and locally of finite
type, being a base change of `M.group`. So
`splitRank_eq_of_perfect_field_unipotent_quotient` of
`Langlands.GroupScheme.Torus.UnipotentQuotientMaximalSplit` gives
`splitRank M.specialFibre = splitRank Q`, and the first statement concludes.
