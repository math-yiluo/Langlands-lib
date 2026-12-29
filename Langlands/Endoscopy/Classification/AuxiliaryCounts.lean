import Langlands.Endoscopy.Classification.ProvisionalPacket
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Integral spectral counts after auxiliary selection -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Provisional
open scoped Classical

/-- Finite spectral terms before dividing by the size of a parameter fibre.
`I` labels the distinguished place and `A` labels the auxiliary tuple. -/
structure SpectralRows (I A J : Type*) where
  localLabel : J → I
  aux : J → A
  weight : J → ℕ

namespace SpectralRows
variable {I A J : Type*} (R : SpectralRows I A J)

/-- A free action of order two on rows with invariant weights and labels.
The labels here are those used for the actual counts. -/
def Paired : Prop :=
  ∃ τ : Equiv.Perm J, Function.Involutive τ ∧ (∀ j, τ j ≠ j) ∧
    (∀ j, R.weight (τ j) = R.weight j) ∧ (∀ j, R.localLabel (τ j) = R.localLabel j) ∧
    ∀ j, R.aux (τ j) = R.aux j

def Admissible (d : ℕ) : Prop := d = 1 ∨ d = 2 ∧ R.Paired

lemma Admissible.positive {R : SpectralRows I A J} {d : ℕ} (h : R.Admissible d) : 0 < d := by
  rcases h with rfl | ⟨rfl, _⟩ <;> decide

variable [Fintype J]

/-- Sum the row weights with a prescribed auxiliary label. -/
def counts (a : A) : I →₀ ℕ :=
  ∑ j, Finsupp.single (R.localLabel j) (if R.aux j = a then R.weight j else 0)

private lemma two_dvd_sum (τ : Equiv.Perm J) (ht : Function.Involutive τ)
    (hf : ∀ j, τ j ≠ j) (w : J → ℕ) (hw : ∀ j, w (τ j) = w j) : 2 ∣ ∑ j, w j := by
  let e := Fintype.equivFin J
  let f : J → ℕ := fun j ↦ if e j < e (τ j) then w j else 0
  have he (j : J) : w j = f j + f (τ j) := by
    dsimp [f]
    rw [ht j, hw j]
    rcases lt_or_gt_of_ne (show e j ≠ e (τ j) from fun h ↦ hf j (e.injective h.symm)) with h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h, not_lt.mpr h.le]
  refine ⟨∑ j, f j, ?_⟩
  calc
    _ = ∑ j, (f j + f (τ j)) := Finset.sum_congr rfl fun j _ ↦ he j
    _ = _ := by rw [Finset.sum_add_distrib, Equiv.sum_comp τ f, two_mul]

lemma divides {d : ℕ} (h : R.Admissible d) (a : A) (i : I) : d ∣ R.counts a i := by
  rcases h with rfl | ⟨rfl, τ, ht, hf, hw, hi, ha⟩
  · exact one_dvd _
  rw [counts, Finsupp.finsetSum_apply]
  apply two_dvd_sum τ ht hf
  intro j
  simp only [hw, hi, ha]

lemma evaluate (a : A) (θ : I → ℂ) :
    ∑ i ∈ (R.counts a).support, (R.counts a i : ℂ) * θ i =
      ∑ j, (R.weight j : ℂ) * θ (R.localLabel j) * (if R.aux j = a then 1 else 0) := by
  change (R.counts a).sum (fun i n ↦ (n : ℂ) * θ i) = _
  rw [counts, Finsupp.sum_finsetSum _ _ _ (by simp) (by intros; simp [add_mul])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.sum_single_index (by simp)]
  split <;> simp

end SpectralRows
end Langlands.Endoscopy.Classification.PacketTable.Provisional
