# Morphisms into relative projective space through a standard chart

For a scheme `S`, `projectiveSpaceOver n S` is the fibre product `S ×_ℤ ℙⁿ_ℤ` with the
integral model, and `projectiveSpaceOver.toIntegralAtUniverse n S` is its second projection.
This module describes the morphisms `T ⟶ ℙⁿ_S` that land in a standard chart `D₊(X i)` by
their first component and a ring map from the chart ring. All declarations live in the
namespace `Langlands.Cohomology.ArtinComparison.TwistFrames`.

## Evaluation of the chart ring

- `ChartRing n i` is the ring of `D₊(X i)` in the integral model: the degree-zero part
  `HomogeneousLocalization.Away (𝒜 n) (X i)` of `ℤ[X₀, …, Xₙ][1/X i]`.
- For a commutative ring `B` and `w : Fin (n + 1) → B` with `w i` a unit, `chartEval i w hw` is
  the ring map `ChartRing n i →+* B` with `a / X i ^ k ↦ a(w) / w i ^ k`
  (`chartEval_mk_mul`): the map `Localization.awayLift` of the evaluation
  `MvPolynomial.eval₂Hom (intCast B) w`, restricted to the degree-zero part. Ring maps from
  `ULift ℤ` are unique (`ringHom_ulift_int_ext`), so ring maps between `ULift ℤ`-algebras are
  algebra maps (`toUliftIntAlgHom`).
- `chartEval_ratio`: it sends the ratio `X l / X i` to `w l / w i`. `chartEval_comp`: it
  commutes with composition by a ring map `B →+* B'`.
- `eq_chartEval`: every ring map `ψ` out of `ChartRing n i` is the evaluation at the values of
  `ψ` on the ratios `X l / X i` (`isUnit_ratio_self`: the value on `X i / X i` is a unit).

## Chart maps

For `a : T ⟶ S` and `ψ : ChartRing n i →+* Γ(T, ⊤)`, `chartMap i a ψ : T ⟶ ℙⁿ_S` is the morphism
into the fibre product with first component `a` and second component
`T ⟶ Spec Γ(T, ⊤) ⟶ Spec (ChartRing n i) ⟶ ℙⁿ_ℤ`, the last map being the open immersion
`Proj.awayι` of the chart.

- `chartMap_fst`, `chartMap_snd`: the two components.
- `comp_chartMap`: precomposition with `g : T' ⟶ T` replaces `a` by `g ≫ a` and `ψ` by its
  composite with `g` on global functions.
- `chartMap_preimage`: the inverse image of the chart `D₊(X i)` under a chart map is all of `T`
  (`awayι_preimage_chartOpen`).
- `chartMap_appLE`: pulling back the regular function `Proj.awayToSection r` on `D₊(X i)` along a
  chart map gives `ψ r`.
- `chartMap_chartEval_eq`: if `w i` and `w j` are both units of `Γ(T, ⊤)`, the chart maps of
  `chartEval i w` and `chartEval j w` agree; a point with homogeneous coordinates `w` does not
  depend on the chart it is read in. The proof compares second components with
  `ProjSpace.specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq` (module
  `Langlands.AlgebraicGeometry.ProjectiveSpace.PointComparison`) and `chartEval_ratio`.
- `exists_eq_chartMap`: a morphism `p : T ⟶ ℙⁿ_S` whose image lies in `D₊(X i)` is a chart map,
  with first component `p ≫ pullback.fst`. The second component factors through the open
  immersion of the chart (`IsOpenImmersion.lift`, `Proj.opensRange_away`), and a morphism into
  an affine scheme is determined by the ring map on global functions.
- `appLE_congr` and `appLE_top_top` are two small facts about `Scheme.Hom.appLE` used in these
  computations.
