# Statements: the Whittaker normalized factor (5.10) for rigid inner twists

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.4,
formula (5.10) (printed pp. 608–609), and Proposition 5.6 (printed pp. 601–604). The Whittaker
normalization is the one of R. Kottwitz and D. Shelstad, *On splitting invariants and sign
conventions in endoscopic transfer* (2012), (5.5.2), modelled by `IsWhittakerNormalizedPrime` in
`Langlands.Endoscopy.TransferFactor.Whittaker`. The factor (5.10) is `IsRigidFactorValue'` of
`Langlands.Endoscopy.Rigid.TransferFactor`. The file states the results and does not prove them.

**Scope.** `RigidWhittakerTrivialStatement`, `RigidWhittakerIndependenceStatement`
and `RigidWhittakerTransferStatement` are vacuous. Their
`TransferFactor.IsQuasiSplitTransferData` requires a correspondence that fails on
$\mu_4$. See the [scope discussion](../TransferFactor/WeilRelativeStatements.md#scope)
and the [relative identity with pinned Weil data](WeilTransferStatement.md).
`RigidWhittakerInvarianceStatement` is independent of this hypothesis.

Kaletha defines, for a rigid inner twist `(ψ, z) : G → G'` and the Whittaker datum `𝔴`,

`Δ'[ė, 𝔴, ψ, z](γ, δ') = Δ'_λ(γ, δ) · ⟨inv(δ, δ'), ṡ_{γ,δ}⟩`      (5.10)

where `Δ'_λ` is the Whittaker normalized factor of `G` in the convention `Δ'`. "We must add an
inverse to (5.1) since we are dealing with Δ' rather than Δ" (Kaletha, p. 608). In
Kottwitz–Shelstad 2012, §5.1, `Δ'` for `(H, s, η)` is the factor `Δ` of the datum
`D' = (H, s⁻¹, η)` (`IsInverseDatum`). `IsWhittakerNormalizedPrime D … D' ε Δ` says that `Δ` is
`ε Δ_0` for `D'`, where the number `ε` stands for the root number `ε_L(V, ψ)`.

For the three assertions using `IsQuasiSplitTransferData`, `F` is a `p`-adic field
(a nonarchimedean local field of characteristic `0`)
with separable closure `K`, and `inv` is the invariant `Local.invariant F K` of its given
valuation and topology. `W` is the canonical extension, `iotaT` a family with the properties of
Theorem 4.8 (`IsKalethaTorusFamily`), and `(H, 𝓗, ṡ, η)` a refined endoscopic datum for
`[Z → G]` refining the standard endoscopic datum `D` (`IsRefinedEndoscopicDatum`). The data of the
Langlands–Shelstad factor of the quasi-split group `G` satisfy `IsQuasiSplitTransferData`; these
conditions involve only the group `D.group`, so they hold for `D'` as well. Finally,
`Δ : H(F) → G(F) → ℂ` satisfies `IsWhittakerNormalizedPrime`.

## `RigidWhittakerTrivialStatement`

Every value of (5.10) for the trivial rigid inner twist `(id, 1)` at `(γ, δ₀)` is `Δ(γ, δ₀)`:
for the trivial twist, (5.10) returns the Whittaker normalized factor of the quasi-split group.
This is the specialization asked of (5.10) in Kaletha's §5.4.

Proof idea: as for `RigidFactorTrivialStatement` in
`Langlands.Endoscopy.Rigid.LanglandsShelstadFactorStatement`, applied to `D'`. Langlands–Shelstad
§3.4 for `D'` gives `Δ(γ, δ₀) = Δ(γ, δ) ⟨inv(δ, δ₀), s_{γ,δ}⁻¹⟩⁻¹ = Δ(γ, δ) ⟨inv(δ, δ₀), s_{γ,δ}⟩`,
because the element `s_T` for `D'` is the inverse of the one for `D`. The factor `ε` cancels.
Theorem 4.8 identifies the Tate–Nakayama pairing with the rigid pairing `⟨inv(δ, δ₀), ṡ_{γ,δ}⟩`.

## `RigidWhittakerIndependenceStatement`

For every rigid inner twist `(ψ, z) : G → G'` realized by `Z`, `γ ∈ H(F)` and `δ' ∈ G'(F)`, any
two values of (5.10) at `(γ, δ')` agree. This is Proposition 5.6 (independence of `δ` and of the
other choices) for (5.10).

Proof idea: `⟨c, ṡ_S⟩ = ⟨c, ṡ_S⁻¹⟩⁻¹`, and `ṡ⁻¹` refines `D'`. So (5.10) for `ṡ` is (5.1) for
`ṡ⁻¹`. The trivial case above gives `IsRigidStableFactor` for `ṡ⁻¹`, and
`RigidFactorIndependenceStatement` of `Langlands.Endoscopy.Rigid.TransferFactorStatement` applies.

## `RigidWhittakerInvarianceStatement`

With no hypothesis on `Δ`: a value of (5.10) at `(γ, δ')` is also a value at `(γ, x δ' x⁻¹)` for
`x ∈ G'(F)`, and for an isomorphism `(f, g) : (ψ₁, z₁) → (ψ₂, z₂)` of rigid inner twists
(`RigidInnerTwist.Iso`) a value for `(ψ₂, z₂)` at `(γ, f(δ'))`. This is the invariance of
Proposition 5.6 for (5.10).

Proof idea: the proof of `RigidFactorInvarianceStatement`. The terms `a`, `b` of
`IsRigidFactorTerms` are unchanged, and only the combination `a · b` differs from (5.1).

## `RigidWhittakerTransferStatement`

Let `(ψ, z) : G → G'` be a rigid inner twist realized by `Z` and `u : Γ → G_sc(K)` a cochain
realizing `ψ⁻¹ : G'_K → G_K` (`IsInnerTwistCochain` for `(isoPoints t.iso).symm`). For values
`w₁`, `w₂` of (5.10) at `(γ₁, δ'₁)`, `(γ₂, δ'₂)` and a value `r` of the relative factor
`Δ(γ₁, δ'₁; γ₂, δ'₂)` of Langlands–Shelstad (3.7) for `G'` and the datum `D'`
(`IsInnerFormRelativeFactorValue`), `w₁ = w₂ · r`. The relative factor for `D'` is the relative
factor `Δ'` of Kottwitz–Shelstad 2012, §5.1, so (5.10) is an absolute transfer factor for `G'` in
the convention `Δ'`. Its special case `γ₁ = γ₂` with `δ'₁`, `δ'₂` stably conjugate is the
transformation of (5.10) under stable conjugacy in `G'(F)`.

Proof idea: (5.10) for `ṡ` is (5.1) for `ṡ⁻¹`, a refinement of `D'`. The function `Δ` is
`ε Δ_0` for `D'`, a transfer factor for `D'` normalized at any pair where it does not vanish
(`IsTransferFactorAt`). `RigidFactorTransferStatement` of
`Langlands.Endoscopy.Rigid.LanglandsShelstadFactorStatement` for `D'` and `ṡ⁻¹` applies.
