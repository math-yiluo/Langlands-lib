# Unfolding integrals over a group along its centre

The module `Langlands.BaseChange.CentralQuotientUnfolding` (namespace
`Langlands.QuotientIntegration`) proves the Weil integration formula for the centre `Z` of a
topological group `G`, written with chosen representatives `Quotient.out q` of the cosets
`q ∈ G / Z`, together with three facts about these representatives.

## Statements

- `exists_center_conj_out`: for `g, x ∈ G / Z` there is `z ∈ Z` with
  `out (g x g⁻¹) = out g · out x · (out g)⁻¹ · z`.
- `exists_center_out_mk`: for `y ∈ G` there is `z ∈ Z` with `out [y] = y · z`.
- `conj_out_eq_of_center_invariant`, `out_mk_eq_of_center_invariant`: a function `Φ` on `G`
  with `Φ (y z) = Φ y` for all `y ∈ G`, `z ∈ Z` satisfies
  `Φ (out (g x g⁻¹)) = Φ (out g · out x · (out g)⁻¹)` and `Φ (out [y]) = Φ y`.
- `isClosed_center`: the centre of a group with a Hausdorff topology for which multiplication
  is continuous is closed.
- `integral_eq_integral_centralQuotient_out` (unfolding along the centre): let `G` be a
  locally compact, second countable Hausdorff topological group with Borel σ-algebras on `G`,
  on `Z \ G` (`LeftQuotient Z`) and on `G / Z`; let `μ` be a measure on `G` finite on compact
  sets, `μZ` a right-invariant s-finite measure on `Z` finite on compact sets, and `νZ` a
  measure on `Z \ G` compatible with `μ` and `μZ` (`IsCompatible Z μ μZ νZ`). Let `μ̄` be the
  image of `νZ` on `G / Z` under the inversion homeomorphism `quotientInversion Z`
  (`Z g ↦ g⁻¹ Z`), and assume `μ̄` is invariant under inversion. Then for every strongly
  measurable `Ψ : G → ℂ` integrable for `μ`, the function
  `q ↦ ∫_Z Ψ (z · out q) dμZ(z)` is integrable for `μ̄` and
  `∫_G Ψ dμ = ∫_{G/Z} ∫_Z Ψ (z · out q) dμZ(z) dμ̄(q)`.

The inversion-invariance hypothesis on `μ̄` holds for `G = GL_n(F)` with Haar measures
(`centralQuotient_isInvInvariant`, module `Langlands.BaseChange.CentralQuotientFormalDegree`).

## Proofs

The statements about representatives follow from `QuotientGroup.mk_out_eq_mul`: the
representative of the coset of `y` is `y` times an element of `Z`; for `g x g⁻¹` one applies
this to `y = out g · out x · (out g)⁻¹`, whose coset is `g x g⁻¹`.

For the unfolding formula, let `κ` be the orbit kernel of `Z` (`orbitKernel`, module
`Langlands.Analysis.Local.QuotientWeilKernel`): `κ (Z g)` is the image of `μZ` under
`z ↦ z g`. Compatibility gives `κ ∘ νZ = μ` (`orbitKernel_comp`). Integrating `Ψ` against the
composite (`Kernel.integral_comp`, `Integrable.integral_comp`) shows that
`I(Z g) = ∫_Z Ψ (z g) dμZ` is integrable for `νZ` with integral `∫_G Ψ dμ`. The function
`F g = ∫_Z Ψ (z g) dμZ` is invariant under left (hence, `Z` being central, right)
multiplication by `Z`, by right invariance of `μZ`; so `I` is the descent of `F` to `Z \ G`
and `F (out [g]) = F g`. The identity
`integral_descend_eq_integral_map_quotientInversion` (module
`Langlands.Analysis.Local.CentralQuotientOrbitalMeasure`) transfers the integral of `I` over
`νZ` to the integral of `q ↦ F (out q)` over `μ̄`. Integrability for `μ̄` follows by
transporting `I` along the inversion homeomorphism (`integrable_map_equiv`) and composing with
inversion on `G / Z`, which preserves `μ̄` (`Integrable.comp_inv`).

## Sources

This is the classical quotient integral formula `∫_G f(g) dg = ∫_{G/Z} ∫_Z f(z g) dz dġ` for the
closed normal subgroup `Z` (Weil's formula). Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, Mém. SMF 124 (2011), DOI 10.24033/msmf.436, source ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, II.2.7 (printed p. 67), uses it in the
normalization `d̄g = dg / dz` of the quotient measure, under which the trace of a test
function on `G(F)` equals the trace, computed modulo the centre, of its central average. The proof here is derived from the Library's compatibility formalism for
quotient measures (`IsCompatible`) and its orbit-kernel interface.
