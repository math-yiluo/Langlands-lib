# Group homomorphisms between pullbacks descend along cofiltered affine limits

The module `Langlands.GroupScheme.Descent.LimitHomSpreading` (namespace
`Langlands.GroupScheme.Descent.LimitSpreading`) shows that a homomorphism, or an isomorphism,
between pullbacks of group schemes to the limit of a cofiltered diagram of affine schemes
comes from some level of the diagram, and that two homomorphisms at a level which agree at
the limit agree at a later level. These are the standard limit arguments for morphisms of
finite presentation (EGA IV₃, Théorème 8.8.2), written for group homomorphisms between
pulled-back groups; Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of
Theorem 1, printed p. 160, use them as "a limit argument". They are derived here from Mathlib's
`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation` and
`Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType` and from the Library's
`AffineLimit.exists_level_map_eq_of_quasiCompact` (module
`Langlands.GroupScheme.Descent.AffineLimitIsomorphism`).

Throughout, `baseChange f` is the actual pullback of group schemes along `f`, and
`pullHom q hf hg a` (module `Langlands.GroupScheme.Descent.Data`) is the pullback along `q`
of a homomorphism `a : (baseChange f).obj G ⟶ (baseChange g).obj H`, viewed between the
pullbacks along `r = q ≫ f` and `s = q ≫ g`.

## The projection of a homomorphism between pullbacks (section `Core`)

For group schemes `G H` over `B` and maps `τ₁ τ₂ : T ⟶ B`, a homomorphism
`a : (baseChange τ₁).obj G ⟶ (baseChange τ₂).obj H` has the projection
`core a : pullback G.X.hom τ₁ ⟶ H.X.left`, its underlying map followed by the first
projection. Since the second coordinate of `a` is forced (`core_w`, `left_eq_lift`), `a` is
determined by `core a` (`core_injective`). The projection of an identity is the first
projection (`core_id`), and of a composite it is computed by `core_comp`. The projection of a
pullback `pullHom q hf hg a` is the canonical map `pullback G.X.hom r ⟶ pullback G.X.hom f`
followed by `core a` (`core_pullHom`). `pullHom_congr` records that pulling back along equal
maps gives the same homomorphism.

For a map `m` of the underlying schemes over `T` whose pullback along `q : U ⟶ T` respects
the group structures, `comparisonHom q hf hg m` is the resulting homomorphism between the
pullbacks along `r` and `s`, built from `pullbackComparison`; `core_comparisonHom` computes its
projection. `pullback_map_eq_of_core` shows that if the projection of `m`, precomposed with
the canonical map, equals the projection of a homomorphism `e` at `U`, then the pullback of
`m` along `q` is `e` up to the comparisons. `pullbackComparison_inv_fst_eq_lift` and
`pullbackComparison_hom_lift` relate `pullbackComparison` to the canonical maps.
`isPullback_pullbackMap` records that the map of pullbacks induced by a map of second factors
is a base change of it.

## Homomorphism equations at a level (section `MonHom`)

`exists_level_isMonHom_of_quasiCompact`: let `D : I ⥤ Scheme` be cofiltered with affine
values, `t : D ⟶ const S`, `c` a limit cone with `c.π.app i ≫ t.app i = p` for all `i`, and
`G H` group schemes over `S` with `G` quasi-compact and `H` locally of finite type over `S`.
If a map `f : G.X ⟶ H.X` over `S` becomes a monoid homomorphism after pullback along `p`, then
there is a level `i` such that its pullback along `t.app j` is a monoid homomorphism for every
`j ⟶ i`. The unit and multiplication equations are equalities of maps over `S` from `S` and
from `G ×_S G`, both quasi-compact over `S`, into `H`, compared after pulling back through the
lax monoidal structure of `Over.pullback`; each holds at a level by
`AffineLimit.exists_level_map_eq_of_quasiCompact`, and a common lower bound is taken.

## The pulled-back group as a limit (section `Limit`)

For `D : I ⥤ Scheme`, `τ : D ⟶ const B` and a group scheme `G` over `B`, `sourceDiagram D τ G`
is the diagram `i ↦ pullback G.X.hom (τ.app i)` and `sourceProjection` its projection to `D`.
For a cone `c` over `D` and `σ : c.pt ⟶ B` with `c.π.app i ≫ τ.app i = σ`, `sourceCone` is the
cone with point `pullback G.X.hom σ`. If `I` is connected and `c` is a limit cone, then
`sourceCone` is a limit cone (`sourceConeIsLimit`): each leg is a pullback square over the
corresponding leg of `c` (`isPullback_pullbackMap`), so Mathlib's
`isLimitOfIsPullbackOfIsConnected` applies. When `D` has affine values, the levels are
quasi-compact (resp. quasi-separated) if `G.X.hom` is, and the transition maps are affine
(instances). `sourceCone_π_eq_lift` and `sourceDiagram_map_eq_lift` write the legs and the
transition maps as canonical maps of pullbacks.

## Levelwise pullbacks (section `LevelPullback`)

For natural transformations `α : D₁ ⟶ D₀` and `β : D₂ ⟶ D₀` of diagrams of schemes,
`levelPullback α β` is the diagram `i ↦ pullback (α.app i) (β.app i)` with projections
`levelPullbackFst` and `levelPullbackSnd`. Given cones `c₀ c₁ c₂` and maps `a : c₁.pt ⟶ c₀.pt`,
`b : c₂.pt ⟶ c₀.pt` compatible with `α` and `β` at every level, `levelPullbackCone` is the
cone with point `pullback a b`, and `levelPullbackConeIsLimit` shows that it is a limit cone
when `c₀`, `c₁` and `c₂` are (limits commute with fibre products; the proof constructs the lift
and checks uniqueness directly).

## Spreading out homomorphisms (section `Spreading`)

Here `I` is cofiltered, `D : I ⥤ Scheme` has affine values, `c` is a limit cone over `D`,
`τ₁ τ₂ : D ⟶ const B`, and `σ₁ σ₂ : c.pt ⟶ B` satisfy `c.π.app i ≫ τₖ.app i = σₖ`; `G H` are
group schemes over `B`.

- `exists_level_eq` (`G` quasi-compact, `H` locally of finite type over `B`): two
  homomorphisms `a b : (baseChange (τ₁.app i)).obj G ⟶ (baseChange (τ₂.app i)).obj H` whose
  pullbacks to the limit agree have equal pullbacks along `D.map f` for some `f : j ⟶ i`. The
  projections of `a` and `b` are maps from the level `i` of `sourceDiagram D τ₁ G` to `H.X.left`
  over `B`, which agree on the limit `sourceCone`; Mathlib's
  `Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType` makes them agree at a later level,
  and `core_injective` concludes.
- `exists_level_lift` (`G` quasi-compact and quasi-separated, `H` locally of finite
  presentation over `B`): every homomorphism `e : (baseChange σ₁).obj G ⟶ (baseChange σ₂).obj H`
  is `pullHom (c.π.app i) _ _ a` for some level `i` and homomorphism `a`. Mathlib's
  `Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`, applied to the limit
  `sourceCone`, factors `core e` through a map `g` at a level `i`; `g` gives a map `m` of
  schemes over the level whose pullback to the limit is `e` (`pullback_map_eq_of_core`), hence
  a monoid homomorphism there. `exists_level_isMonHom_of_quasiCompact`, applied to the diagram
  restricted to `Over i` (still a limit by `Functor.Initial.isLimitWhiskerEquiv`), makes the
  pullback of `m` a homomorphism at a later level, and `comparisonHom` turns it into the
  required `a` (`pullHom_eq_of_core`).
- `exists_level_liftIso` (`G` and `H` quasi-compact, quasi-separated and locally of finite
  presentation over `B`): every isomorphism `e` between the pullbacks to the limit is the
  pullback of an isomorphism at some level. Lift `e.hom` and `e.inv` by `exists_level_lift`,
  move both to a common level (`pullHom_cone_map`), and make the two composites equal to the
  identities at a later level by `exists_level_eq`, using `pullHom_map_comp` and
  `pullHom_map_eq_of_eq` to move equalities along transition maps.
