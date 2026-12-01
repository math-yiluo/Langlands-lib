# Reverse coefficient maps for the inclusion of CM levels

`Langlands/Shimura/PEL/HarrisTaylorCMNormalReverse.lean`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

For small CM levels `V ≤ U`, the coefficient map of the inclusion transporter
`smallCMInclusion D hVU : V ⟶ U` on Harris lattices goes from the lattice `ℒ_U` of `U` to the
lattice `ℒ_V` of `V`: for an admissible exponent `e` of the inclusion
(`CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e`, from
`Langlands.Shimura.PEL.HarrisTaylorCMScaledLevels`), the morphism `⟨V, s⟩ ⟶ ⟨U, s + e⟩` of scaled
levels has lattice map `x ↦ ℓ^e x`, where `ℓ` is the coefficient prime of `p`. In the other
direction the lattices are nested, `ℒ_V ⊆ ℒ_U` (`harrisLattice_mono`, with inclusion
`harrisLatticeInclusion`). The two maps compose to `ℓ^e` in both orders. This module records this
at every finite torsion stage `k` (modulo `ℓ^k`) and makes the reduced lattice inclusion an
equivariant map for the residual group of a common level `T`, the form required by the reverse
transport map `EtaleTransportDatum.reverseMap` of
`Langlands.Shimura.Coefficients.EtaleTransportReverse`.

## Declarations

- `smallCMArrowElement_inclusion`: the element of the finite adelic points attached to the
  inclusion transporter is `1`.
- `cmScaledInclusion D ρ p hVU s e he : ⟨V, s⟩ ⟶ ⟨U, s + e⟩`, the morphism of scaled levels with
  transporter the inclusion (`cmScaledInclusion_hom`).
- `cmHarrisLatticeTransport_cmScaledInclusion`: its lattice map is multiplication by `ℓ ^ e`.
- `cmHarrisTorsionInclusion D ρ p hVU k`: the reduction modulo `ℓ^k` of the inclusion
  `ℒ_V ⊆ ℒ_U`, a map from stage `k` of the torsion system of `V` to that of `U`
  (`cmHarrisTorsionInclusion_mk` computes it on classes).
- `cmHarrisTorsionTransport_comp_inclusion`: the torsion map of `cmScaledInclusion` at stage `k`
  (`cmHarrisTorsionTransport … (le_refl k)`) followed by `cmHarrisTorsionInclusion` is
  `ℓ ^ e • 𝟙`.
- `cmHarrisTorsionInclusion_comp_transport`: `cmHarrisTorsionInclusion` followed by that torsion
  map is `ℓ ^ e • 𝟙`.
- `inverseOppositeEquiv_transporterConj_inclusion`: for `v ∈ V`, the element of the opposite
  level of `U` attached to the conjugate of `v` by the inclusion transporter is the image under
  `V ≤ U` of the element of the opposite level of `V` attached to `v`.
- `cmHarrisTorsionInclusionHom D ρ p hVU k T hTV' hTU'`: `cmHarrisTorsionInclusion` as a map of
  actions of the residual group `V / T` of a level `T` that is normal in `V` and contained in the
  coefficient levels of `V` and `U` at stage `k`, with the actions restricted along the residual
  quotient map of `V` and the transporter residual map of the inclusion
  (`cmHarrisTorsionInclusionHom_hom` gives its underlying map).

## Proofs

`cmHarrisLatticeTransport_cmScaledInclusion`: the lattice map is `x ↦ ℓ^(s + e - s) ρ(1) x`
(`cmHarrisLatticeTransport_coe`, `smallCMArrowElement_inclusion`), and `s + e - s = e`. The two
torsion composites are checked on classes of lattice vectors (`Submodule.Quotient.mk_surjective`):
both send the class of `a` to the class of `ℓ^e a`, by `cmHarrisTorsionTransport_mk`,
`cmHarrisTorsionInclusion_mk` and `harrisLatticeInclusion_coe`. Equivariance of
`cmHarrisTorsionInclusionHom` is checked on representatives `v ∈ V` of the residual group
(`QuotientGroup.induction_on`) and on classes of lattice vectors: by
`inverseOppositeEquiv_transporterConj_inclusion` both actions come from the same element of the
ambient group, and `harrisLatticeInclusion_action` says the lattice inclusion is equivariant.
