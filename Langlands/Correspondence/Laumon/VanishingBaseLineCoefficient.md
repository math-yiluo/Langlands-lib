# Coefficient change of the twists of vanishing cycles by complexes from the base

Module `Langlands.Correspondence.Laumon.VanishingBaseLineCoefficient`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.VanishingBaseLineCoefficientTwist`,
`Langlands.Correspondence.Laumon.ChartConeActionLaws` and
`Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction`.

## A composition identity

* `comp_comp_tensorHom_eq_of_comp_eq`: in a monoidal category, let
  `m : X₀ ⟶ X₁`, `n : X₁ ⟶ P ⊗ Y`, `u : P ⟶ Q`, `v : Q ⟶ R`, `w : P ⟶ R`,
  `s : Y ⟶ Y'`, `u₀ : X₀ ⟶ Z₁`, `v₀ : Z₁ ⟶ Z₂`, `w₀ : X₀ ⟶ Z₂` and
  `t : Z₂ ⟶ R ⊗ Y'`. If `u ≫ v = w`, `u₀ ≫ v₀ = w₀` and
  `m ≫ n ≫ (w ⊗ s) = w₀ ≫ t`, then
  `m ≫ n ≫ ((u ≫ v) ⊗ s) = u₀ ≫ v₀ ≫ t`.

## The coefficient clause on a chart

Let `k` be a field, `f : X ⟶ Spec (endRing k)` a chart over the end trait,
`h` a proof of `StrictTraitGenericPointsWeaklyEtaleStatement`, `a : Λ ⟶ Λ'` a
morphism of commutative coefficient ring objects, `W₀` a complex on `Spec k`
and `B` a complex on `X`. Write `T_a` for the derived extension of scalars
along `a`, `W = strictBaseLine f Λ W₀` for the pullback of `W₀` to the strict
chart and `W' = strictBaseLine f Λ' (baseLineCoefficientChange a W₀)` for the
pullback of `T_a W₀`. Let
`S = (chartConeSystem f h (fun a _ K => chartConeCoefficient f h a K)).toMaps`
be the system of maps on the chosen vanishing cycles transported from the
cones of specialization of the strict chart, with the coefficient comparisons
`chartConeCoefficient` of those cones (modules `ChartConeActionLaws`,
`ChartConeCoefficients` and `VanishingCyclesMapsReduction`).

* `isVanishingBaseLineTwistCoefficient_chart f a W₀ h hW hW' B`: if `W` and
  `W'` are dualizable (`hW`, `hW'`), then
  `IsVanishingBaseLineTwistCoefficient f a W₀ S B θ θ'` holds for the twists
  `θ = vanishingBaseLineTwist f Λ h W₀ B : Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W` and
  `θ' = vanishingBaseLineTwist f Λ' h (T_a W₀) (T_a B)`. Explicitly,

  `T_a(θ) ≫ ψ ≫ ((S.coeff a (Lπ^* B) ≫ S.map Λ' (u_B)) ⊗ c_W)
    = S.coeff a (Lπ^*(B ⊗ W₀|_X)) ≫ S.map Λ' (u_{B ⊗ W₀|_X} ≫ Lπ'^*(c_B)) ≫ θ'`,

  where `ψ` is the tensor comparison `derivedExtendScalarsTensorIso` of `T_a`
  on the strict special fibre, `u` the comparison
  `derivedUpperStarExtendScalarsIso` of `T_a` with the pullback `Lπ^*` to the
  strict chart, `c_W = specialBaseLineCoefficientIso f a W₀` and
  `c_B = baseLineInputCoefficientIso f a W₀ B` (module
  `LocalFourierBaseChange`).

This is the coefficient clause of `IsVanishingBaseLineSystem` (module
`LocalFourierBaseChange`). The compatibility is internal and is not stated in
the literature. SGA 7 II, Exposé XIII (2.1.2.4), printed p. 100, gives the
specialization triangle whose third vertex is the complex of vanishing cycles
`Φ`; Laumon (1987), (2.5.2), printed p. 165, is the setting in which the twists
by complexes from the base field are used.

## Proof

The coefficient comparison `S.coeff a K` is by definition the map transported
from `chartConeCoefficient f h a K` (`VanishingCyclesConeSystem.toMaps_coeff`,
by `rfl`), and `S.map Λ' g` is the transported map of the cone functor
(`toMaps_map`). By `FunctorialCone.transportHom_comp_transportMap`, each
composite `S.coeff a K ≫ S.map Λ' g` is the map transported from
`chartConeCoefficient f h a K ≫ H'(g)` for the cone functor `H'` of `Λ'`. With
these two identities, at `Lπ^* B` and at `Lπ^*(B ⊗ W₀|_X)`, the composition
identity `comp_comp_tensorHom_eq_of_comp_eq` reduces the statement to
`tensorTwist_coefficient_of_eq` (module `VanishingBaseLineCoefficientTwist`),
applied with the third-vertex maps fixed by its hypotheses: the composites
`chartConeCoefficient f h a K ≫ H'(g)` are definitionally the extension of
scalars of the cone triangles (`specializationConeExtendScalars`) followed by
the cone maps of the coefficient comparisons, so these hypotheses hold by
`rfl`. The twist `vanishingBaseLineTwist` is by definition the `tensorTwist`
of the strict-chart cones along the inverse tensorator of `Lπ^*`.

Before the lemma is applied, the definitions `IsVanishingBaseLineTwistCoefficient`,
`baseLineInputCoefficientIso`, `specialBaseLineCoefficientIso`,
`strictBaseLineCoefficientIso` and `chartBaseLineCoefficientIso` are unfolded in
the goal, the second transport identity is stated with the explicit composite
`((derivedExtendScalarsTensorIso a X).hom.app B).app (W₀|_X) ≫ T_a B ◁ u_{W₀}`
of `baseLineInputCoefficientIso`, and `unfold_functor_obj` (module
`Langlands.Tactic.FunctorObjUnfold`) evaluates the objects of composite and
curried functors in the goal and in the three hypotheses. The lemma is then
applied with `hkapply` (module `Langlands.Tactic.KernelCongr`): the category and
monoidal instances of the derived categories in this module differ
syntactically from those of `VanishingBaseLineCoefficientTwist`, and the
conversions between the two presentations are checked by the kernel. Without
the evaluation of functor objects, the argument-by-argument conversion would
compare the object at `(B, W₀|_X)` of the bifunctor `(A, A') ↦ T_a A ⊗ T_a A'`
(written with `Functor.whiskeringLeft₂` and `curriedTensor`), which is the
middle object of the composite in `baseLineInputCoefficientIso`, with the
tensor product `T_a B ⊗ T_a (W₀|_X)`, and pair `B` with `T_a B`. The weakly
étale instance for the generic part of the strict chart is
`weaklyEtale_traitNearbyModel_j h`.
