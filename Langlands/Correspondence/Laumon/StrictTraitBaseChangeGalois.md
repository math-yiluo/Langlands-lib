# Galois compatibility of the strict chart base change

Module `Langlands.Correspondence.Laumon.StrictTraitBaseChangeGalois`. The theorem
`Langlands.Henniart.Laumon.strictChartBaseChangeGaloisCompatibility_proof` proves
`Langlands.Henniart.Laumon.StrictChartBaseChangeGaloisCompatibility`
(module `Langlands.Correspondence.Laumon.StrictTraitBaseChange`) for all its parameters: ring
maps `r : A₀ →+* A₁`, `ι₀`, `ι₁` to the strict end ring with `ι₁ ∘ r = ι₀`, a chart
`f : X ⟶ Spec A₀`, coefficients `Λ`, a complex `B` on `X`, and a Galois element `σ` fixing
`ι₀` and `ι₁` (hypotheses `h₀`, `h₁`). The statement page `StrictTraitBaseChange.md` gives
its meaning and sources. Write `c` for the identification
`strictChartBaseChangeIso r f ι₀ ι₁ h` of the strict charts, `b` for its restriction
`strictChartBaseChangeSpecial` to special fibres, `φ` for the morphism of nearby-cycles models
`strictChartBaseChangeModelHom`, `g_i`, `a_i` for the automorphisms `strictChartGalois` and
`strictChartSpecialGalois` of the two charts, and `γ_i` for the model automorphisms
`traitNearbyModelGalois`.

## Fibre maps

- `strictChartBaseChangeIso_galois`: `g₁ ≫ c.hom = c.hom ≫ g₀`. Both sides are maps into the
  pullback `strictChart ι₀ f`; `pullback.hom_ext` compares their two projections, using that
  `g₀` and `g₁` commute with the projections to the charts (`strictChartGalois_projection`)
  and act by `strictTraitGalois σ` on the structure maps (`pullback.lift_snd`), and that `c`
  is compatible with projections and structure maps
  (`strictChartBaseChangeIso_hom_projection`, `strictChartBaseChangeIso_hom_structure`).
- `strictChartBaseChangeSpecial_galois`: the square `b ≫ a₀ = a₁ ≫ b` of special fibres;
  `strictChartBaseChangeStrictGeneric_galois` and `strictChartBaseChangeGeneric_galois`: the
  same for the generic fibres over `K^nr` and the geometric generic fibres. Each fibre map is a
  `pullback.map`, and `pullback.hom_ext` reduces the square to the previous one (total space,
  then generic fibre over `K^nr`) and to an identity on the trait.

The first and last of these are the first two clauses of the statement.

## The action square

The third clause asks for a commutative square `sq : CommSq b a₁ a₀ b`, which is
`strictChartBaseChangeSpecial_galois`, and for the equation

`L(a₁)^*(m) ≫ act₁ = S ≫ L(b)^*(act₀) ≫ m`

of maps `L(a₁)^* L(b)^* P₀ ⟶ P₁`, where `m = strictChartBaseChangeNearby`, `act_i` are the
two `nearbyCyclesAction` maps, `P_i` the nearby cycles `chartNearbyCycles` on the two charts,
and `S` the square comparison of `sq` at `P₀`. By definition `m` is the pullback exchange of
`φ` at the strict input `K₀` of `X` followed by `Ψ₁(e)`, where `Ψ₁` is the nearby-cycles functor
of the model of the changed chart and `e = strictChartBaseChangeInputIso` identifies the two
pullbacks of `B`. Likewise `act_i` is the pullback exchange of `γ_i` followed by `Ψ_i` of the
inverse of the composition isomorphism along `g_i ≫ proj_i = proj_i`.

The model morphism `γ₁.comp φ` has total map `g₁ ≫ c.hom` and special map `a₁ ≫ b`. Its
pullback exchange is expressed in two ways by the composition laws of weil-conjectures:

- `NearbyCyclesModel.Hom.pullbackExchange_comp_app` for the composite of `γ₁` and `φ`, with
  the composition isomorphisms of `(g₁, c)` and `(a₁, b)`;
- `NearbyCyclesModel.Hom.pullbackExchange_comp_app_of_eq` for `φ` followed by `γ₀`, whose total
  and generic maps are those of `γ₁.comp φ` by the first and last fibre squares above, with
  the composition isomorphisms along `c ≫ g₀ = g₁ ≫ c` and `b ≫ a₀ = a₁ ≫ b`.

The coherence of the input, `compOfEq_inputComparison` of
`Langlands.Correspondence.Laumon.DerivedPullbackCoherence` applied to the input square of `c`
on both sides, relates the two composition isomorphisms on `K₀` through `e` and the projection
identities. `pullbackSquareComparison_hom_app_comp_compOfEq_inv` of the same module writes `S`
followed by the inverse composition isomorphism along `b ≫ a₀ = a₁ ≫ b` as the inverse of the
composition isomorphism of `(a₁, b)`. Together with naturality of the exchanges of `γ₁` and
`φ` (`NatTrans.naturality`), these equations are the hypotheses of `action_square_chase`, an
abstract diagram chase in a category receiving a functor `Ψ` (here `Ψ₁`), whose conclusion is
the required equation.

## Presentation of the terms

Every hypothesis of the chase is stated with the same terms as the target, so that the
kernel compares the conclusion with the statement without unfolding the large natural
transformations involved. Local notations fix these terms. The weil-conjectures composition
laws and `compOfEq_inputComparison` are restated in this form by the transport lemmas
`comp_eq_comp_comp_of_heq` and `comp_comp_eq_comp_comp_of_heq` of
`Langlands.Correspondence.Laumon.DerivedPullbackCoherence`; the object equalities are `rfl`,
and the morphism links are `HEq.rfl` or come from `natTrans_app_heq_of_eq`,
`functor_map_heq_of_eq` and `functor_map_app_heq_of_eq`. The proof uses the private
declarations `CoefficientDerivedCategory`, `originalInput`, `nearbyInputComparison` and
`strictChartBaseChangeInputSquare` of the statement module through `open private`. The main
theorem uses `maxHeartbeats 400000`.

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
