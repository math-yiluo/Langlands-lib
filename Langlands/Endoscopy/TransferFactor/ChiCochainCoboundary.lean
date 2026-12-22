import Langlands.Endoscopy.TransferFactor.DeltaIIITwo

/-! # The coboundary of the χ-data cochain `r_p` (Langlands–Shelstad, Lemma 2.5.A)

For a gauge `p` on a finite set `R` of characters, `gaugeTwoCocycle` is the 2-cocycle
`t_p(σ, τ) = ∏ (-1)^λ` of LS §2.1 in `ℂ^× ⊗ X`, written as a point of
`T̂ = Hom(Y, ℂ^×)`. The product runs over the `λ ∈ R` with `p(λ) = 1`, `p(σ⁻¹λ) = -1` and
`p(τ⁻¹σ⁻¹λ) = 1`. `ChiCochainCoboundaryStatement` is LS Lemma 2.5.A for the cochain
`chiCochain` of module `Langlands.Endoscopy.TransferFactor.ChiEmbedding`: the coboundary of
`r_p` is `t_p`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative

universe u v w x

section Gauge

variable {Γ : Type v} [Group Γ] {X : Type w} [AddCommGroup X] (ρ : Representation ℤ Γ X)
  {Y : Type x} [AddCommGroup Y] (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

open Classical in
/-- LS §2.1 and (2.5): the 2-cocycle `t_p(σ, τ) = ∏ (-1)^λ` attached to a gauge `p` on `R`
(given by the set where it takes the value `1`). The product runs over the `λ ∈ R` with
`p(λ) = 1`, `p(σ⁻¹λ) = -1` and `p((στ)⁻¹λ) = 1`. The factor `(-1)^λ` is the point
`y ↦ (-1)^⟨λ, y⟩` of `Hom(Y, ℂ^×)` (`tensorPoint`). -/
def gaugeTwoCocycle (R : Finset X) (p : X → Prop) (σ τ : Γ) : Multiplicative Y →* ℂˣ :=
  ∏ β ∈ R with p β ∧ ¬ p (ρ σ⁻¹ β) ∧ p (ρ (σ * τ)⁻¹ β), tensorPoint pair (-1) β

end Gauge

/-- Langlands–Shelstad, *On the definition of transfer factors*, Lemma 2.5.A: the coboundary of
the χ-data cochain `r_p` is the 2-cocycle `t_p` of the gauge `p`. The data are a group `W` acting
on lattices `X`, `Y` through `q : W → Γ`, with an invariant pairing; a finite set `R ⊆ X` stable
under `W` and under negation; Weil-side χ-data `χ` on `R`; choices `(Λ, S, v₀, v₁)` as in LS
(2.5); and a gauge `p` on `R`. Then for all `v, w ∈ W`,
`r_p(v) · v(r_p(w)) · r_p(v w)⁻¹ = t_p(σ_v, σ_w)`. -/
def ChiCochainCoboundaryStatement : Prop :=
  ∀ (W : Type u) [Group W] (Γ : Type v) [Group Γ] (q : W →* Γ)
    (X : Type w) [AddCommGroup X] (Y : Type x) [AddCommGroup Y]
    (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y) (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ),
    (∀ σ x y, pair (ρX σ x) (ρY σ y) = pair x y) →
    ∀ R : Finset X, (∀ w, ∀ β ∈ R, ρX (q w) β ∈ R) → (∀ β ∈ R, -β ∈ R) →
    ∀ χ : X → W → ℂˣ, IsWeilChiDatum q ρX R χ →
    ∀ (Λ : Finset X) (S : X → Finset W) (v₀ v₁ : X → W), IsChiChoice q ρX R Λ S v₀ v₁ →
    ∀ p : X → Prop, (∀ β ∈ R, p (-β) ↔ ¬ p β) →
    ∀ v w : W,
      chiCochain q ρX pair R χ p Λ S v₀ v₁ v *
          dualAct q ρY v (chiCochain q ρX pair R χ p Λ S v₀ v₁ w) *
          (chiCochain q ρX pair R χ p Λ S v₀ v₁ (v * w))⁻¹ =
        gaugeTwoCocycle ρX pair R p (q v) (q w)

end Langlands.Endoscopy.TransferFactor
