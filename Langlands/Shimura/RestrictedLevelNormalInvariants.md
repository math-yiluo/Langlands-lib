# The fixed-vector comparison from invariants under normal sublevels

This internal module reduces the fixed-vector comparison for a colimit over
compact open levels (`Langlands.Shimura.RestrictedLevelColimit.FixedVectorComparison`)
to a statement about pairs of levels `V ≤ U` with `V` normal in `U`.

## Setting

`G` is a topological group, `P : ObjectProperty (CompactOpenLevel G)` is a
downward closed property of compact open levels (`IsDownwardClosed P`) with at
least one level, `R` is a commutative ring in the same universe as `G`, and
`F : P.FullSubcategoryᵒᵖ ⥤ ModuleCat R` is a presheaf of `R`-modules on the
levels satisfying `P`. The colimit inclusion of level `U` is `ι F U`, and for
levels `V ≤ U` satisfying `P` the restriction `F(U) → F(V)` is
`F.map (restrictedHom P hVU).op`. An arrow `a : V ⟶ V` of the level category
has an element `a.hom.element`, and `F.map a.op` is its action on `F(V)`.

## Results

- `exists_map_restrictedHom_eq_zero`: a class `x ∈ F(U)` whose image in the
  colimit is zero already restricts to zero at some smaller level `V ≤ U`
  satisfying `P`. This is the description of zero in a filtered colimit of
  modules (`Concrete.colimit_rep_eq_zero` of Mathlib), applied to the
  restricted diagram of `F`; it is why `R` lives in the universe of `G`, the
  universe in which Mathlib proves that the forgetful functor of modules
  preserves filtered colimits.
- `normalCoreLevel U K`: the normal core in `U` of the open subgroup `K`
  (the published `CompactOpenLevel.normalCoreIn`), as a level satisfying `P`.
  It lies in `U` (`normalCoreLevel_le_left`) and in `K`
  (`normalCoreLevel_le_right`), and it is normal in `U`
  (instance `normalCoreLevel_normal`).
- `injective_ι_of_normal`: if, for all levels `V ≤ U` satisfying `P` with `V`
  normal in `U`, the restriction `F(U) → F(V)` is injective, then every
  `ι F U` is injective. Proof: a class killed in the colimit restricts to zero
  at some `K ≤ U`, hence at the normal core of `K` in `U`, and restriction to
  that core is injective.
- `fixedVectorComparison_of_normal`: suppose in addition that `P` is stable
  under conjugation (`IsConjStable P`), that `F` is level-trivial
  (`IsLevelTrivial F`: each self-arrow with element in the level acts as the
  identity), and that for all such normal pairs `V ≤ U` every class
  `y ∈ F(V)` fixed by all arrows `V ⟶ V` with element in `U` is the
  restriction of a class of `F(U)`. Then `FixedVectorComparison F U` holds
  at every level `U` satisfying `P`: `ι F U` is injective with image the
  `U`-fixed vectors of the colimit.

  Proof of the image statement. Classes from level `U` are `U`-fixed by the
  published `translate_ι_apply_of_mem`. Conversely, a `U`-fixed vector `z` is
  `ι F K y` for some level `K` (`exists_ι_apply`). Let `V` be the normal core
  of `K` in `U` and `y'` the restriction of `y` to `V`, so `z = ι F V y'`.
  For an arrow `a : V ⟶ V` with element `u ∈ U`, the published `map_ι` and
  the `U`-invariance of `z` show that `F.map a.op y'` and `y'` have the same
  image in the colimit; since `ι F V` is injective, `y'` is fixed by `a`. By
  hypothesis `y'` is the restriction of some `x ∈ F(U)`, and then
  `ι F U x = ι F V y' = z`.

## Mathematical origin

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*
(2001), III.2, p. 96, state for levels `V ⊂ U` that the cohomology at level
`U` is the `U/V`-invariants of the cohomology at level `V`, and deduce that the
colimit over levels is admissible. The present module is the formal step from
that statement for normal sublevels to the fixed-vector comparison in the
colimit. It proves no statement about cohomology: the hypotheses `hinj` and
`hinv` of `fixedVectorComparison_of_normal` are assumptions here.
