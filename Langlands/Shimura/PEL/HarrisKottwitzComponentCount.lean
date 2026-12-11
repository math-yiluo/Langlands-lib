import Langlands.Shimura.PEL.HarrisKottwitzComponents
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive

/-! # The connected component factor for the Harris signatures -/

noncomputable section

open Algebra NumberField

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ

/-- In the Harris rank range the quotient of the real group by its centre has one
connected component. -/
def HarrisKottwitzComponentCountStatement : Prop :=
  have := ‹IsScalarTower E F A›;
  (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) → componentCount σ = 1

theorem harrisKottwitzComponentCount : HarrisKottwitzComponentCountStatement D C := by
  intro hr
  classical
  let : Module.Finite ℚ A := D.finite_rat
  let q := QuotientGroup.mk' (Subgroup.center G)
  refine Nat.card_eq_one_iff_exists.mpr ⟨ConnectedComponents.mk (q 1), ?_⟩
  intro c
  obtain ⟨δ, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective δ
  let g₁ := (normalized σ g).val
  have hsq : (multiplier σ g₁ : ℝ) ^ 2 = 1 := by
    have h : (multiplier σ g₁) ^ 2 = 1 := (normalized σ g).property
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun r : ℝˣ => (r : ℝ)) h
  have hg₁ : multiplier σ g₁ = 1 := by
    have hpos := D.realMultiplier_positive C hr g₁
    apply Units.ext
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact h
    · change 0 < (multiplier σ g₁ : ℝ) at hpos
      linarith
  have hz : q (scalarPoint σ (scale σ g)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (scalarCentral σ (scale σ g)).property
  have hq : q g₁ = q g := by
    calc
      q g₁ = q (scalarPoint σ (scale σ g)) * q g₁ := by rw [hz, one_mul]
      _ = q g := by rw [← map_mul, scalarPoint_mul_normalized]
  obtain ⟨γ, hγ, hγ₀, hγ₁, _⟩ := exists_multiplierOne_curve D C g₁ hg₁
  have hcont : Continuous (q ∘ γ) := QuotientGroup.continuous_mk.comp hγ
  change ConnectedComponents.mk (q g) = ConnectedComponents.mk (q 1)
  rw [← hq]
  apply ConnectedComponents.coe_eq_coe'.mpr
  apply (isConnected_range hcont).subset_connectedComponent
  · exact ⟨0, by simp only [Function.comp_apply, hγ₀]⟩
  · exact ⟨1, by simp only [Function.comp_apply, hγ₁]⟩

end Langlands.Shimura.KottwitzReal
