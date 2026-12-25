import Langlands.Stabilization.Descent.DescentAverage
import Mathlib.Tactic.Ring

/-! # Character cancellation and normalized descent averages -/

namespace Langlands.Stabilization.Descent

open Filter

universe u v w

private lemma transfer_sum_zero {P₀ J D : Type u} [CommGroup P₀] [Fintype P₀] [Fintype J]
    (χ : P₀ →* ℂˣ) (δ : J → ℂˣ)
    (he : ∀ j, ∃ e : P₀ ≃ J, ∀ p, δ (e p) / δ j = (χ p)⁻¹)
    (hlift : Nonempty J → (∀ p, χ p = 1) → Nonempty D)
    (hD : IsEmpty D) : ∑ j, (δ j : ℂ) = 0 := by
  rcases isEmpty_or_nonempty J with hJ | hj
  · simp
  obtain ⟨e, h⟩ := he (Classical.choice hj)
  have hδ (x : P₀) := div_eq_iff_eq_mul.mp (h x)
  by_contra hn
  apply hD.false (Classical.choice (hlift hj ?_))
  intro y
  apply inv_eq_one.mp
  apply Units.ext
  apply mul_right_cancel₀ hn
  rw [Units.val_one, one_mul, ← e.sum_comp (fun j => (δ j : ℂ)), Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft y)
  intro x
  change ↑((χ y)⁻¹) * (δ (e x) : ℂ) = (δ (e (y * x)) : ℂ)
  rw [hδ, hδ, map_mul, mul_inv, mul_assoc, Units.val_mul, Units.val_mul, Units.val_mul]

private lemma normalized_double_sum {D : Type u} [Fintype D] [Nonempty D] {U : D → Type v}
    [∀ d, Fintype (U d)] [∀ d, Nonempty (U d)] {E : Type w} [AddCommGroup E] [Module ℂ E]
    (a : ∀ d, U d → E) (n : ℂ) (b : E) (h : ∀ d u, n • a d u = b) :
    (n / Nat.card D) • descentAverage a = b := by
  have hD : (Nat.card D : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := D)).ne'
  have hinner (d : D) : n • ((Nat.card (U d) : ℂ)⁻¹ • ∑ u, a d u) = b := by
    have hU : (Nat.card (U d) : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := U d)).ne'
    rw [smul_comm, Finset.smul_sum]
    simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Nat.card_eq_fintype_card, inv_smul_smul₀ hU]
  rw [div_eq_inv_mul, mul_smul, descentAverage, Finset.smul_sum]
  simp only [hinner, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    ← Nat.card_eq_fintype_card, inv_smul_smul₀ hD]

private lemma cancel_local_weight (C c τ v r l R : ℝ) (hne : R ≠ 0)
    (hR : R = C⁻¹ * τ * r⁻¹ * l * v⁻¹) (hc : c = l⁻¹) :
    C * c * R = τ * r⁻¹ * v⁻¹ := by
  have hC : C ≠ 0 := by intro h; exact hne (by simp [hR, h])
  have hl : l ≠ 0 := by intro h; exact hne (by simp [hR, h])
  rw [hc, hR]
  calc
    _ = (C * C⁻¹) * (l * l⁻¹) * (τ * r⁻¹ * v⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hC, mul_inv_cancel₀ hl, one_mul, one_mul]

/-- The two evaluations and the simplified per-class contribution. -/
theorem descentAverageEvaluation : DescentAverageStatement := by
  intro P₀ J D _ _ _ _ χ δ he hlift Δ
  have hzero : IsEmpty D → Δ = 0 := transfer_sum_zero χ δ he hlift
  refine ⟨hzero, ?_⟩
  intro ι G _ ω E _ _ f U _ _ s h g δ' a hvan hcomp C c τ v r l R hR hc
  have hv : ∀ᶠ W in atTop, IsEmpty J → descentAverage (a W) = 0 := by
    rcases isEmpty_or_nonempty J with hJ | hj
    · exact (hvan hJ).mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ hE => (hE.false (Classical.choice hj)).elim
  filter_upwards [hv, hcomp] with W hw hW
  dsimp only
  have hfirst : Δ • f = (R : ℂ) • descentAverage (a W) := by
    rcases isEmpty_or_nonempty D with hD | hD
    · simp [hzero hD, descentAverage]
    rcases isEmpty_or_nonempty J with hJ | hj
    · simp [Δ, hw hJ]
    obtain ⟨e, _⟩ := he (Classical.choice hj)
    have hP : Nat.card P₀ = Fintype.card J := (Nat.card_congr e).trans Nat.card_eq_fintype_card
    rw [show (R : ℂ) = (Fintype.card J : ℂ) / Nat.card D by
      simp only [R, hP, Complex.ofReal_div, Complex.ofReal_natCast]]
    symm
    apply normalized_double_sum
    intro d u
    rw [(hW d u).1]
    simp only [(hW d u).2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      mul_smul, smul_eq_mul, a]
  refine ⟨fun _ => hfirst, ?_, ?_⟩
  · rw [hfirst, descentAverage, Finset.smul_sum, Finset.smul_sum (r := (↑(C⁻¹) : ℂ))]
    apply Finset.sum_congr rfl
    intro d _
    rw [← mul_smul (↑(C⁻¹) : ℂ), ← Complex.ofReal_mul, hR d]
    simp only [mul_assoc]
  · rw [hfirst, ← mul_smul, ← Complex.ofReal_mul, descentAverage, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d _
    let : Nonempty D := ⟨d⟩
    have hne : R ≠ 0 := div_ne_zero (by exact_mod_cast (Nat.card_pos (α := P₀)).ne')
      (by exact_mod_cast (Nat.card_pos (α := D)).ne')
    rw [cancel_local_weight _ _ _ _ _ _ _ hne (hR d) (hc d)]

end Langlands.Stabilization.Descent
