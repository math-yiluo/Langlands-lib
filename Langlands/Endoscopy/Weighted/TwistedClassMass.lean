import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Fourier inversion of twisted class masses with a varying truncation -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory
open scoped Classical

variable {S C : Type*} [AddCommGroup S] [Fintype S] [Fintype C]
  (i : C → S) (w : C → ℂ)

/-- A coefficient of a spectrum whose character evaluation at `l` counts
exactly the classes of invariant `-l`, with the given masses. -/
def ClassSpectrum (χ : AddChar S ℂ) (z : ℂ) : Prop :=
  ∃ T : AddChar S ℂ → ℂ, T χ = z ∧ ∀ l : S,
    ∑ ψ : AddChar S ℂ, ψ l * T ψ = ∑ c, if i c = -l then w c else 0

namespace ClassSpectrum
variable {i w} {χ : AddChar S ℂ} {z : ℂ}

/-- The two minus signs, in the Fourier projector and the class invariant,
leave a positive evaluation of the character. -/
theorem inversion (h : ClassSpectrum i w χ z) :
    (Nat.card S : ℂ) * z = ∑ c, χ (i c) * w c := by
  obtain ⟨T, rfl, hT⟩ := h
  calc
    _ = ∑ ψ : AddChar S ℂ, (∑ l, (ψ - χ) l) * T ψ := by
      simp only [AddChar.sum_eq_ite, sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Nat.card_eq_fintype_card]
    _ = ∑ l : S, χ (-l) * ∑ ψ : AddChar S ℂ, ψ l * T ψ := by
      simp only [Finset.sum_mul, AddChar.sub_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ψ _ => by ring
    _ = ∑ c, ∑ l : S, χ (-l) * (if i c = -l then w c else 0) := by
      simp only [hT, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (-i c)]
      · simp
      · intro l _ hl
        rw [ite_eq_right (fun e => hl (neg_eq_iff_eq_neg.mp e.symm)), mul_zero]
      · simp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f : C → X → ℂ}

/-- If the chosen coefficient is constant for almost every truncation, only
the individual class masses need to be integrated. -/
theorem integral (hf : ∀ c, Integrable (f c) μ)
    (h : ∀ᵐ x ∂μ, ClassSpectrum i (fun c => f c x) χ z) :
    (μ.real Set.univ : ℂ) * ((Nat.card S : ℂ) * z) =
      ∑ c, χ (i c) * ∫ x, f c x ∂μ := by
  calc
    _ = ∫ _ : X, (Nat.card S : ℂ) * z ∂μ := by rw [integral_const, Complex.real_smul]
    _ = ∫ x, ∑ c, χ (i c) * f c x ∂μ := integral_congr_ae (h.mono fun _ hx => hx.inversion)
    _ = _ := by
      rw [integral_finsetSum _ (fun c _ => (hf c).const_mul _)]
      exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _

/-- Count with a prescribed centralizer constant, degree exponent and finite symmetry index. -/
theorem count {n q r : ℕ} {a J : ℂ} (hv : μ.real Set.univ ≠ 0)
    (hn : Nat.card S = n) (hf : ∀ c, Integrable (f c) μ)
    (h : ∀ᵐ x ∂μ, ClassSpectrum i (fun c => f c x) χ z)
    (hJ : (∑ c, χ (i c) * ∫ x, f c x ∂μ) = a * (q : ℂ) ^ r * J) :
    z = (a / (μ.real Set.univ : ℂ)) * (q : ℂ) ^ r / n * J := by
  have he := integral hf h
  rw [hJ, hn] at he
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hn ▸ Nat.card_pos.ne')
  have hv' : (μ.real Set.univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  apply mul_left_cancel₀ hv'
  apply mul_left_cancel₀ hc
  rw [mul_left_comm, he]
  field_simp

end ClassSpectrum
end Langlands.Endoscopy.Weighted
