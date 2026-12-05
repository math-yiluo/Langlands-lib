# The exchange along an automorphism of the end trait intertwines the actions

Let `g` be an endomorphism of a chart `f : X → Spec(endRing k)` over `Spec ν`,
with compatible extensions `νs`, `νK`, `νΩ`, `τ` of `ν`. Let
`h : StrictTraitGenericPointsWeaklyEtaleStatement` be the hypothesis that the
generic points of the strict target trait are weakly étale (the Library proves
it as `strictTraitGenericPointsWeaklyEtale`). Assume the induced endomorphism
`traitEndStrictChart` of the strict chart is an isomorphism. Let
`S : VanishingCyclesMaps (endStrictRingHom k) f` be maps on the chosen
vanishing cycles. Assume that its maps `Φ(u)` (hypothesis `hmap`) and its
arithmetic actions (hypothesis `hact`) are the transports from the functorial
cones of specialization `chartSpecializationCone Λ f h`. The system built from
`chartConeSystem` has this form (`exists_isSystem_chartConeSystem` in
`Langlands.Correspondence.Laumon.LocalFourierReflectionProof`).

- `isIso_map_of_isFunctorial`: under functorial maps, `Φ`
  of an isomorphism is an isomorphism, with inverse `Φ` of the inverse. This
  uses the composition and identity laws of `IsFunctorial`.
- `traitEndThird_comp_map_intertwining`: let `t` be an exchange along the model
  endomorphism whose third component is the transport through
  `chartSpecializationCone Λ f h` of the third component of
  `chartModelConeTriangleHom` (hypothesis `h₃`). Let `κ : Lg^* B ⟶ B'`. Then
  the composite `traitEndThird t ≫ Φ(Lπ^* κ)` intertwines the action of `σ` on
  `Φ(B)` with that of `σ'` on `Φ(B')` whenever `σ' ∘ νΩ = νΩ ∘ σ`. The
  intertwining is through the composition isomorphisms of derived pullbacks
  along `s ≫ s_σ = s_σ' ≫ s`.

## Proof of `traitEndThird_comp_map_intertwining`

The theorem instantiates `chartModel_vanishing_intertwining` (module
`Langlands.Correspondence.Laumon.ChartModelGaloisIntertwining`) with the
following data:

- the endomorphisms `traitEndStrictChart`, `traitEndSpecial` and
  `traitEndGeometricGeneric`;
- the Galois squares `traitEndStrictChart_galois`, `traitEndSpecial_galois` and
  `traitEndGeometricGeneric_galois` of
  `Langlands.Correspondence.Laumon.TraitEndGaloisSquares`;
- the input identification `traitEndInputIso` and its coherence
  `traitEndInputIso_galois`.

Five hypotheses remain: the coherence, the two actions, the third component and
the map `Φ(Lπ^* κ)`. Each is discharged from `traitEndInputIso_galois`, `hact`,
`h₃` and `hmap`, and the conclusion is converted the same way. All of these
conversions use `exact_opaque` with `leftDerivedUpperStarCompOfEq` kept
opaque. The propositions differ there only in how implicit objects are
written, and keeping the composition isomorphism opaque avoids an expensive
unfolding in the kernel.
