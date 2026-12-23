# The pairing term of (5.1) under `ṡ ↦ ṡ⁻¹`

Module: `Langlands.Endoscopy.Rigid.SL2PairingInverse`, namespace `Langlands.Endoscopy.Rigid`.

Replacing the refined endoscopic element `ṡ` by `ṡ⁻¹` inverts the pairing term
`b = ⟨inv(δ, δ'), ṡ_{γ,δ}⟩` of T. Kaletha's normalized factor (5.1) (*Rigid inner forms of
real and p-adic groups*, Ann. of Math. 184 (2016), §5.3) and keeps the other data. Used by
`Langlands.Endoscopy.Rigid.SL2FactorProof` for the second part of
`Langlands.Endoscopy.Rigid.SL2.SL2RigidPairingStatement`.

## Declarations

- `IsTransportedRefinement.inv`: if `ṡ_S` is transported from `ṡ`, then `ṡ_S⁻¹` is transported
  from `ṡ⁻¹` with the same projection.
- `torusPairing_inv`: `⟨c, ṡ_S⁻¹⟩ = ⟨c, ṡ_S⟩⁻¹`.
- `IsRigidFactorTerms.inv`: if `(a, b)` are terms of (5.1) for `ṡ`, then `(a, b⁻¹)` are terms
  for `ṡ⁻¹`, with the same `δ`, tori, `κ`, `c`, `j̄` and `ṡ_S⁻¹`.
- `isRigidFactorValue_inv_of_sq`: if every pairing term `b` for `ṡ` has `b² = 1` under a
  condition `P` and `b² = -1` under `¬P`, then a value `v = a b⁻¹` of (5.1) for `ṡ` is a value
  for `ṡ⁻¹` under `P` (there `b⁻¹ = b`) and `-v` is a value for `ṡ⁻¹` under `¬P` (there
  `b⁻¹ = -b`).
