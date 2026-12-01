# Natural multiples of stagewise trace maps

`Langlands/CategoryTheory/StagewiseTrace.lean`, namespace
`Langlands.CategoryTheory.StagewiseTrace`. The file imports only Mathlib.

Let `res : P ⟶ Q` be a natural transformation of diagrams `P Q : J ⥤ C` in a preadditive
category, and let `t j : Q.obj j ⟶ P.obj j` be maps at each stage, not assumed natural, with
`res ≫ t = M • 𝟙` and `a • (t ≫ res) = S` for a natural endomorphism `S` of `Q`. Then
`(a * M) • t` is natural: the difference `D = Q.map κ ≫ t - t ≫ P.map κ` satisfies
`a • (D ≫ res) = 0`, hence `(a * M) • D = a • (D ≫ res ≫ t) = 0`. This is how traces defined
stage by stage, through choices that are compatible only up to bounded multiples, give a trace
between the limits of the diagrams. The module also passes to the limits for diagrams of actions
`J ⥤ Action V G`, where the trace is between the underlying objects of the limits.

## Declarations

- `naturality res S t a M h1 h2 κ`: for `h1 : ∀ j, res.app j ≫ t j = M • 𝟙 _` and
  `h2 : ∀ j, a • (t j ≫ res.app j) = S.app j`,
  `Q.map κ ≫ ((a * M) • t j') = ((a * M) • t j) ≫ P.map κ`.
- `natTrans res S t a M h1 h2 : Q ⟶ P`, the natural transformation with components
  `(a * M) • t j` (`natTrans_app`).
- `res_comp_natTrans`: `res ≫ natTrans … = (a * M * M) • 𝟙 P`.
- `natTrans_comp_res`: `natTrans … ≫ res = M • S`.
- `lim_additive`: the limit functor `lim : (J ⥤ C) ⥤ C` of a preadditive category with limits of
  shape `J` is additive.

For diagrams `P Q : J ⥤ Action V G` with a natural transformation `res : P ⟶ Q`, a finite family
`σ : ι → (Q ⟶ Q)` and maps `t j : (Q.obj j).V ⟶ (P.obj j).V` of underlying objects with
`h1 : ∀ j, (res.app j).hom ≫ t j = M • 𝟙 _` and
`h2 : ∀ j, a • (t j ≫ (res.app j).hom) = a • ∑ i, ((σ i).app j).hom`:

- `actionSum σ a`, the natural endomorphism `a • ∑ i, σ i` of the diagram `Q ⋙ Action.forget V G`
  of underlying objects (`actionSum_app`).
- `actionNatTrans res σ t a M h1 h2 : Q ⋙ forget ⟶ P ⋙ forget`, the instance of `natTrans` for
  the underlying diagrams (`actionNatTrans_app`: components `(a * M) • t j`), with
  `whiskerRight_comp_actionNatTrans` and `actionNatTrans_comp_whiskerRight` its two composites
  with the underlying transformation of `res`.
- `forget_map_lim_map`: the underlying map of `lim.map τ` for `τ : F ⟶ F'` is `lim.map` of the
  underlying transformation, through the identifications `preservesLimitIso` of the underlying
  objects of the limits.
- `limitTrace … : (lim.obj Q).V ⟶ (lim.obj P).V`, the limit of `actionNatTrans` through these
  identifications (assuming `V` has limits of shape `J`).
- `lim_map_hom_comp_limitTrace`: `(lim.map res).hom ≫ limitTrace … = (a * M * M) • 𝟙 (lim.obj P).V`.
- `limitTrace_comp_lim_map_hom`: `limitTrace … ≫ (lim.map res).hom = (M * a) • ∑ i, (lim.map (σ i)).hom`.

## Proofs

`naturality` is the computation in the introduction: by `h2` and naturality of `res` and `S`,
`a • (D ≫ res.app j') = Q.map κ ≫ S.app j' - S.app j ≫ Q.map κ = 0`, and by `h1`,
`D ≫ res.app j' ≫ t j' = M • D`. The composites of `natTrans` with `res` are checked
componentwise from `h1` and `h2`. `lim_additive` checks additivity of `lim.map` after composing
with the limit projections. `forget_map_lim_map` is the naturality of
`preservesLimitNatIso (Action.forget V G)`. In the two limit composites, the underlying maps of
`lim.map res` and `lim.map (σ i)` are rewritten with `forget_map_lim_map`; the identifications
cancel, functoriality of `lim` combines the transformations, the composites of
`actionNatTrans` give the multiples, and additivity of `lim` (`lim_additive`) and of the forgetful
functor moves the multiples and the sum outside.
