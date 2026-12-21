import Langlands.Endoscopy.Weighted.RadicalGrade
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Fin

/-! # Haar integration over the fibres of a finite radical grade -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory
open scoped Classical

universe u l m a d b

section Fibres

variable {U : Type u} [AddCommGroup U] {S : AddSubgroup U}
  {B : Type b} [AddCommGroup B] (r : S →+ B)

/-- A fibre viewed in the ambient additive group, where Haar measure lives. -/
private def gradeFibre (b : B) : Set U := {n | ∃ h : n ∈ S, r ⟨n, h⟩ = b}

private lemma gradeFibre_translate (x : S) :
    gradeFibre r (r x) = (fun n => -x.val + n) ⁻¹' gradeFibre r 0 := by
  ext n
  constructor
  · rintro ⟨hn, he⟩
    refine ⟨S.add_mem (S.neg_mem x.property) hn, ?_⟩
    change r (-x + ⟨n, hn⟩) = 0
    rw [map_add, map_neg, he, neg_add_cancel]
  · rintro ⟨h, he⟩
    have hn := (S.add_mem_cancel_left (S.neg_mem x.property)).mp h
    refine ⟨hn, ?_⟩
    change r (-x + ⟨n, hn⟩) = 0 at he
    rw [map_add, map_neg] at he
    exact add_left_cancel (he.trans (neg_add_cancel (r x)).symm)

variable [TopologicalSpace U] [IsTopologicalAddGroup U]
  [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [μ.IsAddHaarMeasure]
  [Fintype B]

/-- The common mass of the fibres and the resulting index formula. -/
private lemma gradeFibre_mass (hr : Function.Surjective r)
    (ho : IsOpen (gradeFibre r 0)) (hc : IsCompact (gradeFibre r 0)) :
    (∀ b, μ.real (gradeFibre r b) = μ.real (gradeFibre r 0)) ∧
    μ.real (S : Set U) = Fintype.card B * μ.real (gradeFibre r 0) := by
  have hm (b : B) : MeasurableSet (gradeFibre r b) ∧ μ (gradeFibre r b) = μ (gradeFibre r 0) := by
    obtain ⟨x, rfl⟩ := hr b
    rw [gradeFibre_translate]
    exact ⟨(ho.preimage (continuous_const.add continuous_id)).measurableSet,
      measure_preimage_add μ _ _⟩
  have he (b : B) : μ.real (gradeFibre r b) = μ.real (gradeFibre r 0) :=
    congrArg ENNReal.toReal (hm b).2
  have hd : Pairwise (fun a b => Disjoint (gradeFibre r a) (gradeFibre r b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro n ⟨_, ha⟩ ⟨_, hb⟩
    exact hab (ha.symm.trans hb)
  have hu : (S : Set U) = ⋃ b, gradeFibre r b := by
    ext n
    rw [Set.mem_iUnion]
    exact ⟨fun hn => ⟨_, hn, rfl⟩, fun ⟨_, hn, _⟩ => hn⟩
  refine ⟨he, ?_⟩
  rw [hu, measureReal_iUnion_fintype hd (fun b => (hm b).1)
    (fun b => (hm b).2.trans_ne hc.measure_lt_top.ne)]
  simp [he, nsmul_eq_mul]

end Fibres

/-- Multiply the successive index identities before dividing by an endpoint volume. -/
private lemma volume_product (v : ℕ → ℝ) {k : ℕ} (w : Fin k → ℝ)
    (h : ∀ i, v i.val = w i * v (i.val + 1)) : v 0 = (∏ i, w i) * v k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlast : v k = w (Fin.last k) * v (k + 1) := h (Fin.last k)
    rw [Fin.prod_univ_castSucc, mul_assoc, ← hlast]
    exact ih (fun i => w i.castSucc) (fun i => h i.castSucc)

/-- Integrate the inflated test fibre by fibre and compute the radical lattice
volume ratios from the orders of successive grades. -/
theorem radicalGrade : RadicalGradeStatement.{u, l, m, a, d, b} := by
  intro U _ _ _ _ _ _ dN _
  constructor
  · intro L _ M _ e f T P S hsplit A _ _ D _ _ B _ _ i j p q r hr hC hp ψ rea avg reaM y
    by_cases hy : y ∈ P
    · let g := fun b : B => ψ (i (q ⟨y, hy⟩) + j b)
      have hsum : (fun n => rea (e y + f n)) =
          fun n => ∑ b : B, (gradeFibre r b).indicator (fun _ => g b) n := by
        funext n
        by_cases hn : n ∈ S
        · have ht := (hsplit y n).mpr ⟨hy, hn⟩
          simp [rea, ht, hp ⟨y, hy⟩ ⟨n, hn⟩ ht, g, gradeFibre, Set.indicator_apply, hn]
        · have ht : e y + f n ∉ T := fun h => hn ((hsplit y n).mp h).2
          simp [rea, ht, gradeFibre, hn]
      have hm (b : B) : MeasurableSet (gradeFibre r b) := (hC b).1.measurableSet
      have hi (b : B) (_ : b ∈ Finset.univ) :
          Integrable ((gradeFibre r b).indicator (fun _ => g b)) dN :=
        (integrableOn_const (C := g b) (hC b).2.measure_lt_top.ne).integrable_indicator (hm b)
      obtain ⟨he, hS⟩ := gradeFibre_mass r dN hr (hC 0).1 (hC 0).2
      rw [hsum]
      refine ⟨integrable_finsetSum _ hi, ?_⟩
      have hcard : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [integral_finsetSum _ hi, hS, Complex.ofReal_mul, Complex.ofReal_natCast,
        mul_comm (Fintype.card B : ℂ)]
      simp only [reaM, dite_eq_left hy, avg, ← mul_assoc, mul_inv_cancel_right₀ hcard]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_indicator_const _ (hm b), he, Complex.real_smul]
    · have hz : (fun n => rea (e y + f n)) = fun _ => (0 : ℂ) := by
        funext n
        have ht : e y + f n ∉ T := fun h => hy ((hsplit y n).mp h).1
        simp [rea, ht]
      rw [hz]
      exact ⟨integrable_zero _ _ _, by simp [reaM, hy]⟩
  · intro k S hS B _ _ r hr hle hker v c
    have hstep (i : Fin k) : v i.val = Fintype.card (B i) * v (i.val + 1) := by
      have hzero : gradeFibre (r i) 0 = (S (i.val + 1) : Set U) := by
        ext n
        exact ⟨fun ⟨hn, he⟩ => (hker i ⟨n, hn⟩).mp he,
          fun hn => ⟨hle i hn, (hker i ⟨n, hle i hn⟩).mpr hn⟩⟩
      have h := hS (i.val + 1) i.isLt
      rw [← hzero] at h
      have hm := (gradeFibre_mass (r i) dN (hr i) h.1 h.2).2
      rw [hzero] at hm
      exact hm
    have hv : 0 < v k := ENNReal.toReal_pos
      ((hS k le_rfl).1.measure_pos dN ⟨0, (S k).zero_mem⟩).ne'
      (hS k le_rfl).2.measure_lt_top.ne
    have hratio : v 0 / v k = c := (div_eq_iff hv.ne').mpr
      (volume_product v (fun i => Fintype.card (B i)) hstep)
    exact ⟨hratio, by rw [← hratio, inv_div]⟩

end Langlands.Endoscopy.Weighted
