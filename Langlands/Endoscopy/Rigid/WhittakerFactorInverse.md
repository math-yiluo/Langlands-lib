# The factor (5.10) for `ṡ` is the factor (5.1) for `ṡ⁻¹`

The formulas come from T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3,
formula (5.1) (printed p. 600), and §5.4, formula (5.10) (printed p. 608). The notions are those
of `Langlands.Endoscopy.Rigid.TransferFactor`.

Kaletha's factor (5.10) multiplies `Δ'(γ, δ)` by the pairing `⟨inv(δ, δ'), ṡ_{γ,δ}⟩`, where (5.1)
divides `Δ(γ, δ)` by it. Since the pairing is a character in the refined element, (5.10) for `ṡ`
is (5.1) for `ṡ⁻¹` with the same function in the place of `Δ`. The module proves this for the
Lean definitions, with the same choices of `δ`, tori, isomorphisms and classes on both sides.

## Declarations

- `ReductiveDualPlus.inv_inv` gives `(ṡ⁻¹)⁻¹ = ṡ` in `Z(Ĥ̄)⁺` (`ReductiveDualPlus`, the group of
  characters `Multiplicative (YbarPlusRed hX) →* ℂˣ`, inverted pointwise).
- `isRigidFactorTerms_inv_iff` identifies terms `(a, b)` for `ṡ⁻¹` with terms `(a, b⁻¹)` for `ṡ`.
- `isRigidFactorValue'_iff_inv` says that `v` is a value of (5.10) (`IsRigidFactorValue'`) for `ṡ` at
  `(γ, δ')` if and only if it is a value of (5.1) (`IsRigidFactorValue`) for `ṡ⁻¹` at `(γ, δ')`.
- `isRigidFactorValue_iff_inv` gives the same with the roles of (5.1) and (5.10) exchanged.
- `isRigidStableFactor_inv_iff` says that `IsRigidStableFactor` for `ṡ⁻¹` holds if and only if every
  value of (5.10) for `ṡ` and the trivial rigid inner twist at `(γ, δ₀)` is `Δ(γ, δ₀)`.

## Proofs

`ReductiveDualPlus.inv_inv` is checked pointwise (`MonoidHom.ext`, `MonoidHom.inv_apply`).
The module `Langlands.Endoscopy.Rigid.SL2PairingInverse` supplies `IsRigidFactorTerms.inv`.
It keeps the auxiliary data except for `ṡ_S`, which it replaces by `ṡ_S⁻¹`. It uses
`IsTransportedRefinement.inv` for the transport and `torusPairing_inv` for the pairing.
The forward direction of `isRigidFactorTerms_inv_iff` applies
`IsRigidFactorTerms.inv` to `ṡ⁻¹` and rewrites with `ReductiveDualPlus.inv_inv`.
The reverse direction inverts the terms for `ṡ` and cancels the two inversions of `b`.
Thus `isRigidFactorValue'_iff_inv` turns `v = a · b` into `v = a · (b⁻¹)⁻¹` and back.
Both `isRigidFactorValue_iff_inv` and `isRigidStableFactor_inv_iff` follow from it.
