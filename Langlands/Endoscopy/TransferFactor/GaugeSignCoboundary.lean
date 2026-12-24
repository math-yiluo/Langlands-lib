import Langlands.Endoscopy.TransferFactor.ChiCochainCoboundaryProof

/-! # The product of three gauge signs is a coboundary

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), Corollary
2.4.B, in an exact form: for gauges `p₁, p₂, p₃` on a finite set of roots `R`,
`s_{p₁/p₂}(σ) s_{p₁/p₃}(σ) s_{p₂/p₃}(σ) = t · σ(t)⁻¹` with
`t = ∏ (-1) ⊗ β` over the `β ∈ R` with `p₁(β) = p₃(β) = 1` and `p₂(β) = -1`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative

universe u v w x

namespace ChiCochainCoboundary

/-- The parity identity behind `gaugeSign_mul_mul`, checked on all `2⁶` truth values: `aᵢ` is the
value of the `i`-th gauge at `β`, `bᵢ` its value at `σ⁻¹β`, and the primed values are those at
`-β` and `-σ⁻¹β`, where a gauge takes the opposite values. -/
theorem parity_identity_three (a₁ b₁ a₂ b₂ a₃ b₃ a₁' b₁' a₂' b₂' a₃' b₃' : Prop)
    (ha₁ : a₁' ↔ ¬ a₁) (hb₁ : b₁' ↔ ¬ b₁) (ha₂ : a₂' ↔ ¬ a₂) (hb₂ : b₂' ↔ ¬ b₂)
    (ha₃ : a₃' ↔ ¬ a₃) (hb₃ : b₃' ↔ ¬ b₃) :
    (ind (signCond a₁ b₁ a₂ b₂) + ind (signCond a₁ b₁ a₃ b₃) + ind (signCond a₂ b₂ a₃ b₃) +
        (ind (signCond a₁' b₁' a₂' b₂') + ind (signCond a₁' b₁' a₃' b₃') +
          ind (signCond a₂' b₂' a₃' b₃'))) % 2 =
      (ind (a₁ ∧ ¬ a₂ ∧ a₃) + ind (b₁ ∧ ¬ b₂ ∧ b₃) +
        (ind (a₁' ∧ ¬ a₂' ∧ a₃') + ind (b₁' ∧ ¬ b₂' ∧ b₃'))) % 2 := by
  obtain rfl := propext ha₁
  obtain rfl := propext hb₁
  obtain rfl := propext ha₂
  obtain rfl := propext hb₂
  obtain rfl := propext ha₃
  obtain rfl := propext hb₃
  by_cases a₁ <;> by_cases b₁ <;> by_cases a₂ <;> by_cases b₂ <;> by_cases a₃ <;> by_cases b₃ <;>
    simp [ind, signCond, *]

section Three

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {X : Type w} [AddCommGroup X] (ρX : Representation ℤ Γ X)
  {Y : Type x} [AddCommGroup Y] (ρY : Representation ℤ Γ Y) (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

open Classical in
/-- `t = ∏ (-1) ⊗ β` over the `β ∈ R` with `p₁(β)`, `¬ p₂(β)` and `p₃(β)`. -/
def gaugeTriple (R : Finset X) (p₁ p₂ p₃ : X → Prop) : Multiplicative Y →* ℂˣ :=
  ∏ β ∈ R with p₁ β ∧ ¬ p₂ β ∧ p₃ β, tensorPoint pair (-1) β

/-- **LS Corollary 2.4.B, exact form.** For gauges `p₁, p₂, p₃` on `R`,
`s_{p₁/p₂}(σ_w) s_{p₁/p₃}(σ_w) s_{p₂/p₃}(σ_w) = t · w(t)⁻¹` with `t = gaugeTriple R p₁ p₂ p₃`. -/
theorem gaugeSign_mul_mul (hpair : ∀ σ x y, pair (ρX σ x) (ρY σ y) = pair x y)
    (R : Finset X) (hR : ∀ w, ∀ β ∈ R, ρX (q w) β ∈ R) (hneg : ∀ β ∈ R, -β ∈ R)
    (p₁ p₂ p₃ : X → Prop) (h₁ : ∀ β ∈ R, p₁ (-β) ↔ ¬ p₁ β) (h₂ : ∀ β ∈ R, p₂ (-β) ↔ ¬ p₂ β)
    (h₃ : ∀ β ∈ R, p₃ (-β) ↔ ¬ p₃ β) (w : W) :
    gaugeSign ρX pair R p₁ p₂ (q w) * gaugeSign ρX pair R p₁ p₃ (q w) *
        gaugeSign ρX pair R p₂ p₃ (q w) =
      gaugeTriple pair R p₁ p₂ p₃ * (dualAct q ρY w (gaugeTriple pair R p₁ p₂ p₃))⁻¹ := by
  classical
  simp only [gaugeSign_eq_sgnProd, gaugeTriple, prod_filter_eq_sgnProd,
    dualAct_sgnProd q ρX ρY pair hpair R hR, sgnProd_inv, sgnProd_mul]
  apply sgnProd_eq_of_parity pair R p₁ hneg h₁
  intro β hβ
  have h1 : ρX (q w)⁻¹ β ∈ R := by
    rw [← map_inv]
    exact hR w⁻¹ β hβ
  simp only [map_neg]
  exact parity_identity_three _ _ _ _ _ _ _ _ _ _ _ _ (h₁ β hβ) (h₁ _ h1) (h₂ β hβ) (h₂ _ h1)
    (h₃ β hβ) (h₃ _ h1)

end Three

end ChiCochainCoboundary

end Langlands.Endoscopy.TransferFactor
