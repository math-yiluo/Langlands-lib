import Langlands.Endoscopy.TransferFactor.DeltaIIITwo

/-! # Independence of the χ-data cochain from the choices (Langlands–Shelstad §2.5)

Langlands–Shelstad, *On the definition of transfer factors*, §2.5, p. 18: the cochain
`r_p = s_{p/p₀} r_{p₀}` built from χ-data changes only by a 1-coboundary when the choices made in
its construction (the representatives `λ` of the orbits, the representatives `w_i` of
`W_{±λ} \ W`, and `v₀`, `v₁`) are changed. This file states the result for the cochain
`chiCochain` of the χ-data embeddings `IsChiEmbedding`, at the gauge `basePositive P b` of a base.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

universe u v w x y

/-- Langlands–Shelstad §2.5, p. 18: for Weil-side χ-data `χ` on the roots of a root pairing `P`
whose Galois actions are compatible with `P`, and for two systems of choices `(Λ, S, v₀, v₁)` and
`(Λ', S', v₀', v₁')` as in LS (2.5), the cochains `r_p` of the two systems for the gauge `p` of the
base `b` differ by a 1-coboundary of `W` in `T̂ = Hom(Y, ℂ^×)`:
`r'_p(w) = h · r_p(w) · (w h)⁻¹` for some `h ∈ T̂`. -/
def ChiChoiceChangeStatement : Prop :=
  ∀ {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
    {ι : Type w} [Fintype ι] {X : Type x} [AddCommGroup X] {Y : Type y} [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) (b : P.Base) (ρX : Representation ℤ Γ X)
    (ρY : Representation ℤ Γ Y) (χ : X → W → ℂˣ)
    (Λ Λ' : Finset X) (S S' : X → Finset W) (v₀ v₁ v₀' v₁' : X → W),
    IsGaloisRootPairing ρX ρY P →
    IsWeilChiDatum q ρX (pairingRootFinset P) χ →
    IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁ →
    IsChiChoice q ρX (pairingRootFinset P) Λ' S' v₀' v₁' →
    ∃ h : Multiplicative Y →* ℂˣ, ∀ w : W,
      chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ' S' v₀' v₁' w =
        h * chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b)
          Λ S v₀ v₁ w * (dualAct q ρY w h)⁻¹

end Langlands.Endoscopy.TransferFactor
