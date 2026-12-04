import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiencyStatement
import Langlands.Covering.KazhdanPatterson.KPReducibilityComparisonProfiles
import Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Mathlib.Algebra.Polynomial.Roots

/-! # Strict annihilating polynomials from centered cuspidal words -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Polynomial

universe uG uV uW

/-- A linear endomorphism has a strict annihilator when one monic polynomial,
all of whose complex roots have norm below one, annihilates it. -/
def HasStrictAnnihilator {W : Type uW} [AddCommGroup W] [Module ℂ W] (T : Module.End ℂ W) :
    Prop :=
  ∃ p : ℂ[X], p.Monic ∧ (∀ t, p.IsRoot t → ‖t‖ < 1) ∧ aeval T p = 0

/-- A strict annihilator of the whole operator is a strict annihilator at every vector. -/
theorem HasStrictAnnihilator.hasStrictLocalSpectrum {W : Type uW} [AddCommGroup W]
    [Module ℂ W] {T : Module.End ℂ W} (h : HasStrictAnnihilator T) :
    HasStrictLocalSpectrum T := by
  obtain ⟨p, hp, hr, h0⟩ := h
  unfold HasStrictLocalSpectrum
  exact fun x => ⟨p, hp, hr, by rw [h0, LinearMap.zero_apply]⟩

variable {G : Type uG} [Group G] {A : Rep.{uV} ℂ G}

/-- A scalar Jacquet filtration with all scalar norms below one has a single
monic annihilator whose roots have norms below one. -/
theorem hasStrictAnnihilator_of_strict_gradedScalars {m : ℕ}
    (s : ObjectRepFiltration A m) (z : G) (c : Fin m → ℂ)
    (hgr : ∀ i x, (s.gradedRepresentation i).ρ z x = c i • x) (hc : ∀ i, ‖c i‖ < 1) :
    HasStrictAnnihilator (A.ρ z) := by
  unfold HasStrictAnnihilator
  refine ⟨∏ i : Fin m, (X - C (c i)), monic_prod_X_sub_C c Finset.univ, ?_,
    CentralEigenspaceSplitting.aeval_prod_eq_zero s z c hgr⟩
  intro t ht
  simp only [Polynomial.IsRoot, eval_prod, eval_sub, eval_X, eval_C] at ht
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp ht
  rw [sub_eq_zero.mp hi]
  exact hc i

/-- The noninteger comparison shuffle has a strict annihilator at a central
element with norm given by a nonempty proper prefix of its centered labels. -/
theorem hasStrictAnnihilator_of_comparison_prefix {m k j : ℕ} {a b : ℝ}
    (ha : (k : ℝ) < a) (ha' : a < (k : ℝ) + 1) (hj₀ : 0 < j) (hj : j < k + 2)
    (hb : 0 < b) (hb' : b < 1) (s : ObjectRepFiltration A m) (z : G) (c : Fin m → ℂ)
    (hgr : ∀ i x, (s.gradedRepresentation i).ρ z x = c i • x)
    (hc : ∀ i, ∃ p : Equiv.Perm (Fin (k + 2)), IsReducibilityComparisonShuffle p ∧
      ‖c i‖ = b ^ (∑ l : Fin j,
        (reducibilityComparisonWord k a (p (Fin.castLE hj.le l)) - reducibilityComparisonMean k a))) :
    HasStrictAnnihilator (A.ρ z) := by
  apply hasStrictAnnihilator_of_strict_gradedScalars s z c hgr
  intro i
  obtain ⟨p, hp, hi⟩ := hc i
  rw [hi]
  exact Real.rpow_lt_one hb.le hb' (sum_reducibilityComparisonWord_centered_prefix_pos ha ha' hp hj₀ hj)

/-- Centering the descending word of length `m` leaves a positive sum on
each nonempty proper prefix. -/
theorem sum_descendingWord_centered_prefix_pos {m j : ℕ} (hj₀ : 0 < j) (hj : j < m) :
    0 < ∑ i : Fin j, ((m : ℝ) - 1 - i.val - ((m : ℝ) - 1) / 2) := by
  have heq : ∑ i : Fin j, ((m : ℝ) - 1 - (i.val : ℝ) - ((m : ℝ) - 1) / 2) =
      (j : ℝ) * ((m : ℝ) - j) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Classification.sum_fin_val_real]
    ring
  rw [heq]
  exact div_pos (mul_pos (by exact_mod_cast hj₀) (sub_pos.mpr (by exact_mod_cast hj))) (by norm_num)

end Langlands.KazhdanPatterson
