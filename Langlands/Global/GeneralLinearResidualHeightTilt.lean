import Langlands.Global.GeneralLinearResidualHeightAverage
import Langlands.Global.GeneralLinearResidualPairedHeight

/-! # A common exponential factor for reflected height tests -/
noncomputable section
open Set Filter Langlands.Analysis
open scoped Topology ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)

/-- Exponent of the norm estimate for the product of the exponential factor
and the one-variable averages. -/
def heightTilt (r y : Y) (K : ℝ) : ℝ :=
  K * (∑ i, y i * r i) + ∑ i, max (y i) 0

private theorem heightTilt_nonpos {v r : Y} (he : ∑ i, v i ^ 2 = ∑ i, r i ^ 2) :
    ∃ A : ℝ, ∀ K : ℝ, A ≤ K → heightTilt r (v - r) K ≤ 0 := by
  by_cases hv : v = r
  · subst v
    exact ⟨0, fun K _ => by simp [heightTilt]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have h : 0 < ∑ j, (v j - r j) ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  have heq : ∑ j, (v j - r j) ^ 2 = (∑ j, v j ^ 2) - ∑ j, r j ^ 2 -
      2 * ∑ j, (v - r) j * r j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply]; ring
  rw [heq, he, sub_self] at h
  have hh : 0 < -(∑ j, (v - r) j * r j) := by linarith
  refine ⟨(∑ i, max ((v - r) i) 0) / -(∑ j, (v - r) j * r j), fun K hK => ?_⟩
  unfold heightTilt
  linarith [(div_le_iff₀ hh).mp hK]

private theorem heightTilt_add_smul (r v y : Y) (K T : ℝ) (ht : 0 ≤ T)
    (hy : heightTilt r y K ≤ 0) : heightTilt r (v + T • y) K ≤ heightTilt r v K := by
  have h : (∑ i, max (v i + T * y i) 0) ≤ (∑ i, max (v i) 0) + T * ∑ i, max (y i) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact max_le (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) ht))
      (add_nonneg (le_max_right _ _) (mul_nonneg ht (le_max_right _ _)))
  have ha := mul_nonpos_of_nonneg_of_nonpos ht hy
  simp only [heightTilt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum] at ha ⊢
  linarith

theorem exists_heightTilt (r : Y) : ∃ K B : ℝ, ∀ (T : ℝ), 0 ≤ T →
    ∀ v : Y, (v = r ∨ ∃ e : W, v = -(r ∘ e)) → heightTilt r (v + T • (v - r)) K ≤ B := by
  let w : Option W → Y := fun e => match e with
    | none => r
    | some τ => -(r ∘ τ)
  have hw (e : Option W) : ∑ i, w e i ^ 2 = ∑ i, r i ^ 2 := by
    cases e with
    | none => rfl
    | some τ => simpa only [w, Pi.neg_apply, Function.comp_apply, neg_sq] using
        Equiv.sum_comp τ (fun i => r i ^ 2)
  choose A hA using fun e => heightTilt_nonpos (hw e)
  obtain ⟨K, hK⟩ := (finite_range A).bddAbove
  obtain ⟨B, hB⟩ := (finite_range (fun e => heightTilt r (w e) K)).bddAbove
  refine ⟨K, B, fun T ht v hv => ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e : Option W, v = w e := by
    rcases hv with h | ⟨τ, h⟩
    · exact ⟨none, h⟩
    · exact ⟨some τ, h⟩
  exact (heightTilt_add_smul r (w e) _ K T ht (hA e K (hK (mem_range_self e)))).trans
    (hB (mem_range_self e))

/-- The real part used in the exponential estimate after scaling by `T`. -/
def scaledHeightTilt (s z : Z) (T K : ℝ) : ℝ :=
  heightTilt (fun i => (s i).re) (fun i => (T * (z i - s i)).re) K

theorem exists_scaledHeightTilt (s : Z) : ∃ K B : ℝ, ∀ T : ℝ, 0 < T →
    ∀ z : Z, (∀ i, (z i).re = (1 + T⁻¹) * (s i).re) →
    scaledHeightTilt s z T K ≤ B ∧ ∀ e : W, scaledHeightTilt s (reflectedHeight z ∘ e) T K ≤ B := by
  let r := fun i => (s i).re
  obtain ⟨K, B, h⟩ := exists_heightTilt r
  refine ⟨K, B, fun T ht z hz => ?_⟩
  have hb (u : Z) (v : Y) (hv : v = r ∨ ∃ e : W, v = -(r ∘ e))
      (hu : ∀ i, (u i).re = (1 + T⁻¹) * v i) : scaledHeightTilt s u T K ≤ B := by
    have he : (fun i => (T * (u i - s i)).re) = v + T • (v - r) := by
      funext i
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        zero_mul, sub_zero, hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, r]
      field_simp
      ring
    rw [scaledHeightTilt, he]
    exact h T ht.le v hv
  refine ⟨hb z r (Or.inl rfl) hz, fun e => hb _ _ (Or.inr ⟨e, rfl⟩) ?_⟩
  intro i
  simp [reflectedHeight, hz, r]

end Langlands.Global.GeneralLinearResidual
