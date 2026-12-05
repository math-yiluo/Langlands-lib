# Relative cohomology of fixed vectors as a presheaf on compact open levels

The module `Langlands.Shimura.LevelRelativeCohomologyPresheaf` organizes the relative Lie algebra
cohomology of the vectors fixed by a compact open level into a presheaf on compact open levels,
and defines the pointwise direct sum of a family of presheaves of modules. It proves only the
functoriality needed for these definitions.

## Translation of fixed vectors

Let `σG` be a representation of a group `G` on a complex vector space `W`, commuting with a
representation `σK` of a group `K` and an action `σL` of a complex Lie algebra `L` on `W`
(hypotheses `hK`, `hL`), let `P` be a Harish-Chandra pair for `(K, L)` and let `(ξK, ξL)` be an
action of the pair on a second space `E`. For subgroups `U`, `U'` of `G` and `g ∈ G` with
`g⁻¹ U' g ⊆ U`, the module `Langlands.Shimura.PEL.HarrisTaylorCMNaturalRelativeComparison`
defines the map

  `LevelHecke.fixedLevelTranslateCohomology g : H^q(P; W^U ⊗ E) → H^q(P; W^{U'} ⊗ E)`

induced by `σG g` on fixed vectors. This module proves, in the namespace
`Langlands.Shimura.LevelHecke`:

- `fixedLevelTranslateCohomology_one`: translation by `1` (from `U` to itself) is the identity;
- `fixedLevelTranslateCohomology_mul`: if `g⁻¹ U' g ⊆ U` and `g'⁻¹ U'' g' ⊆ U'`, translation by
  `g' * g` from `U` to `U''` is translation by `g` followed by translation by `g'`.

Both are proved at the level of coefficient intertwiners, by checking on pure tensors
`v ⊗ e`, and then by `cohomologyMap_id` and `cohomologyMap_comp`.

## The presheaf

For a topological group `G`, `levelTensorCohomology σK σL hK hL P ξK ξL q U` is the module
`H^q(P; W^U ⊗ E)` for a compact open level `U` (`CompactOpenLevel G`), and

  `levelTensorCohomologyPresheaf σK σL hK hL P ξK ξL q : (CompactOpenLevel G)ᵒᵖ ⥤ ModuleCat ℂ`

sends `U` to it. An arrow `U' ⟶ U` of `CompactOpenLevel G` has an element `g` with
`g⁻¹ U' g ⊆ U`; the presheaf sends its opposite to `fixedLevelTranslateCohomology g`, so that
`σG g` maps `U`-fixed vectors to `U'`-fixed vectors. The functor laws are the two lemmas above,
because identities have element `1` and the composite `a ≫ b` in the opposite category has
element `b.unop.element * a.unop.element`. The simp lemma
`levelTensorCohomologyPresheaf_map_hom` records the map. When `W` is a space of functions on
which `G` acts by right translation, the presheaf is `U ↦ H^q(P; W^U ⊗ E)` with right
translation by `g` along the arrows.

## Direct sums of presheaves

`Langlands.Shimura.directSumPresheaf F`, for a family `F : ι → C ⥤ ModuleCat ℂ` of functors on
any category `C`, is the functor `X ↦ ⨁ i, (F i).obj X` with `DirectSum.lmap` of the component
maps on arrows (`directSumPresheaf_map_hom`). The functor laws follow from `DirectSum.lmap` on
the inclusions `DirectSum.lof`.
