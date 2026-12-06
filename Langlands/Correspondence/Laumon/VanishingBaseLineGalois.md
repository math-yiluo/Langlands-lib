# Equivariance of the twists of vanishing cycles by complexes from the base

Module `Langlands.Correspondence.Laumon.VanishingBaseLineGalois`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.VanishingBaseLineGaloisTwist`,
`Langlands.Correspondence.Laumon.ChartConeMapExchange` and
`Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction`.

Let `k` be a field, `f : X ⟶ Spec (endRing k)` a chart over the end trait,
`h` a proof of `StrictTraitGenericPointsWeaklyEtaleStatement`, `Λ` a
coefficient ring object, `W₀` a complex on `Spec k` whose pullback
`W = strictBaseLine f Λ W₀` to the strict chart is dualizable (`hW`), and `B`
a complex on `X`. For a choice `coeff` of coefficient comparisons of the cones
of specialization, `S = (chartConeSystem f h coeff).toMaps` is the system of
maps on the chosen vanishing cycles obtained by transporting the strict-chart
cones with their arithmetic action (modules `ChartConeActionLaws` and
`VanishingCyclesMapsReduction`), and `vanishingBaseLineTwist f Λ h W₀ B`
(module `VanishingBaseLineTwist`) is the twist
`Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W`.

* `vanishingBaseLineTwist_galois f Λ h W₀ coeff hW B σ hσ`: for every Galois
  automorphism `σ` compatible with `endStrictRingHom k` (`hσ`),

  `L(s_σ)^*(θ) ≫ μ⁻¹ ≫ (S.act B σ ⊗ specialFibreAction (W₀|_X) σ)
    = S.act (B ⊗ W₀|_X) σ ≫ θ`

  for `θ = vanishingBaseLineTwist f Λ h W₀ B`, where `s_σ` is the induced
  automorphism of the strict special fibre and `μ` the tensorator of
  `L(s_σ)^*`. For `hσ = strictRingGalois_comp_endStrictRingHom σ` this is the
  last clause of `IsVanishingBaseLineTwist f Λ W₀ S hW B θ` (module
  `LocalFourierBaseChange`): the twist takes the arithmetic action on
  `Φ(B ⊗ W₀|_X)` to the tensor product of the actions on `Φ(B)` and on
  `Li^* W`. SGA 7 XIII (2.1.2.4), printed p. 100, gives the specialization
  triangle defining `Φ`; this equivariance is not stated there and follows
  from the functorial cone tensor comparison and its compatibility with
  exchange (modules `DerivedConeTensorTwistIntertwining`,
  `ChartConeGaloisTensor`).

## Proof

The action `S.act` is by definition the map transported from the third
component of `chartActTriangle` (`VanishingCyclesConeSystem.toMaps_act`, by
`rfl`), and the Library lemma `chartActTriangle_hom₃_eq_galoisExchange`
(module `ChartConeMapExchange`) writes that component as the exchange
`chartGaloisExchange` followed by the cone map of the composition isomorphism
of `L(g_σ)^* Lπ^* ≅ Lπ^*`. These two identities, at `B` and at
`B ⊗ W₀|_X`, are the hypotheses of `tensorTwist_galois_of_eq` (module
`VanishingBaseLineGaloisTwist`), whose conclusion is the statement once
`vanishingBaseLineTwist`, `specialFibreAction` and `toMaps` are unfolded. The
lemma is applied with `hkapply` (module `Langlands.Tactic.KernelCongr`): the
category and monoidal instances of the derived categories in this module
differ syntactically from those of `VanishingBaseLineGaloisTwist`, and the
conversions between the two presentations are checked by the kernel. The
weakly étale instance for the automorphism of the strict chart comes from its
invertibility (`isIso_strictChartGalois`, `MorphismProperty.of_isIso`).
