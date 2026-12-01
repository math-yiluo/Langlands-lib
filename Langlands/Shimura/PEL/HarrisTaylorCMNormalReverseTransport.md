# Reverse transport maps for the inclusion of CM levels

`Langlands/Shimura/PEL/HarrisTaylorCMNormalReverseTransport.lean`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

For small CM levels `V ≤ U` and an admissible exponent `e` of the inclusion, the morphism
`cmScaledInclusion D ρ p hVU s e he : ⟨V, s⟩ ⟶ ⟨U, s + e⟩` of scaled levels (from
`Langlands.Shimura.PEL.HarrisTaylorCMNormalReverse`) has, at each torsion stage `k`, a transport
map of Harris's coefficient sheaves `cmHarrisTransportSheafMap` (from
`Langlands.Shimura.PEL.HarrisTaylorCMLevelTransport`), from the restriction along the étale level
map `φ : S_V ⟶ S_U` of the stage-`k` coefficient sheaf of `U` to the stage-`k` coefficient sheaf of
`V`. This module constructs the map in the opposite direction induced by the lattice inclusion
`ℒ_V ⊆ ℒ_U` and proves that the two compose to `ℓ^e` in both orders, where `ℓ` is the coefficient
prime of `p`. It is the arithmetic part of the trace along the finite étale cover `S_V ⟶ S_U`
built in `Langlands.Shimura.PEL.HarrisTaylorCMNormalReverseGeometric`.

The module works under the hypotheses of the published CM tower (the representability statement
`q` and the statements it depends on, the dual-scheme statements `existence` and `geometry`, and
the coarse rigidity `hRigid` of all small CM levels); `φ` is any étale map equal to the map of the
scheme tower `cmSchemeTower … q` on the inclusion.

## Declarations

- `cmHarrisReverseSheafMap … hVU s e he k φ hφ`: the reverse transport map
  `EtaleTransportDatum.reverseMap` of the standard transport datum `cmHarrisTransportDatum` of the
  inclusion at stage `k`, with the reverse coefficient map `cmHarrisTorsionInclusionHom`
  (the reduction modulo `ℓ^k` of `ℒ_V ⊆ ℒ_U`, equivariant for the residual group of the standard
  common level `cmScaledTransportLevel`). The torsor needed by `reverseMap` is the geometric
  torsor of the coefficient level of `U` at stage `k` over `S_U`
  (`cmNormalGeometricTorsor_of_dominantCriterion`). It goes from the stage-`k` coefficient sheaf
  of `V` to the restriction along `φ` of the stage-`k` coefficient sheaf of `U`.
- `cmHarrisTransportSheafMap_reverse`: the transport map followed by the reverse map is
  `ℓ ^ e • 𝟙`.
- `cmHarrisReverseSheafMap_transport`: the reverse map followed by the transport map is
  `ℓ ^ e • 𝟙`.

## Proofs

Both identities are `EtaleTransportDatum.sheafMap_reverseMap` and
`EtaleTransportDatum.reverseMap_sheafMap` applied to the standard transport datum, with the
coefficient identities `cmHarrisTorsionTransport_comp_inclusion` and
`cmHarrisTorsionInclusion_comp_transport` of `HarrisTaylorCMNormalReverse`; the normality of the
standard common level (`cmScaledTransportLevel_normal`) is supplied as an instance.
