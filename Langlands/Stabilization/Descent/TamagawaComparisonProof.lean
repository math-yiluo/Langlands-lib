import Langlands.Stabilization.Descent.TamagawaComparison

/-! # Two volume computations on the same quotient -/

namespace Langlands.Stabilization.Descent

open MeasureTheory Set
open scoped Pointwise

private theorem component_volume {Q X : Type*} [Group Q] [Finite Q] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (p : X → Q)
    (hm : ∀ q, MeasurableSet (p ⁻¹' {q}))
    (hl : ∀ q : Q, ∃ e : X → X, MeasurePreserving e μ μ ∧ ∀ y, p (e y) = p y * q) :
    μ.real univ = Nat.card Q * μ.real (p ⁻¹' {1}) := by
  classical
  let _ := Fintype.ofFinite Q
  have hf (q : Q) : μ.real (p ⁻¹' {q}) = μ.real (p ⁻¹' {1}) := by
    obtain ⟨e, he, heq⟩ := hl q
    have hpre : e ⁻¹' (p ⁻¹' {q}) = p ⁻¹' {1} := by
      ext y
      simp [heq]
    rw [measureReal_def, ← he.measure_preimage (hm q).nullMeasurableSet, hpre]
    rfl
  have h := sum_measureReal_preimage_singleton (μ := μ) Finset.univ
    (f := p) (fun q _ => hm q)
  simpa only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.coe_univ,
    preimage_univ, Nat.card_eq_fintype_card] using h.symm

private theorem rational_volume {G X : Type*} [Group G] {H L : Subgroup G}
    [H.Normal] [H.FiniteIndex] [MeasurableSpace X] {μ : Measure X}
    [MulAction (L ⧸ H.subgroupOf L) X] [MeasurableConstSMul (L ⧸ H.subgroupOf L) X]
    [SMulInvariantMeasure (L ⧸ H.subgroupOf L) X μ] {t : Set X}
    (hgen : H ⊔ L = ⊤) (ht : IsFundamentalDomain (L ⧸ H.subgroupOf L) t μ) :
    μ.real univ = (H.index : ℝ) * μ.real t := by
  have hi : Nat.card (L ⧸ H.subgroupOf L) = H.index := by
    change H.relIndex L = H.index
    rw [← Subgroup.relIndex_sup_left L H, hgen, Subgroup.relIndex_top_right]
  have h := ht.measure_eq_card_smul_of_smul_ae_eq_self univ (fun g => by simp)
  rw [univ_inter, hi] at h
  simpa only [measureReal_def, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    using congrArg ENNReal.toReal h

/-- The local and rational component factors in the Tamagawa comparison. -/
theorem tamagawaComparison : TamagawaComparisonStatement := by
  intro G _ H L _ _ J C Z _ _ _ _ _ c M N _ _ r _ _ X _ μ _ _ _ _
    t p κ vH τH τI hgen ht hm hl hv x hH hI
  have h := (rational_volume hgen ht).symm.trans (component_volume μ p hm hl)
  rw [Nat.card_prod, ← Subgroup.index_ker, Nat.cast_mul] at h
  have hi : (H.index : ℝ) ≠ 0 := by exact_mod_cast H.index_ne_zero_of_finite
  have hc : (Nat.card C : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := C)).ne'
  have hvol : μ.real t = (H.index : ℝ)⁻¹ * (Nat.card C : ℝ)⁻¹ * c.ker.index * vH := by
    apply mul_left_cancel₀ hi
    rw [h, hv]
    field_simp
  refine ⟨hvol, ?_⟩
  rw [hH, hI, hvol]
  ring

end Langlands.Stabilization.Descent
