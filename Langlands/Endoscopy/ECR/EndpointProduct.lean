import Langlands.Endoscopy.ECR.EndpointPairs
import Mathlib.RingTheory.Derivation.Basic

/-! # Two endpoint derivations on a product -/

noncomputable section
namespace Langlands.Endoscopy.ECR.EndpointProduct
open Finset GradedDerivative

variable {A : Type*} [CommRing A] {I : Type*} [DecidableEq I]
    (D : Derivation ℤ A A)

private theorem differentiate (u : Finset I) (f : I → A) :
    D (∏ i ∈ u, f i) = ∑ i ∈ u, D (f i) * ∏ j ∈ u.erase i, f j := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [prod_insert hi,D.leibniz,smul_eq_mul,smul_eq_mul,ih,sum_insert hi,erase_insert hi,
      add_comm,mul_comm _ (D (f i)),mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := by rintro rfl; contradiction
    rw [erase_insert_of_ne hji.symm,prod_insert (notMem_mono (erase_subset _ _) hi)]
    ac_rfl

variable [Fintype I]

/-- Differentiate the factors still marked `true`, changing the mark at the
chosen index to `false`. -/
theorem remove (s : Finset I) (f : I → Bool → A) (b : A) (hb : D b = 0)
    (ho : ∀ i, D (f i true) = f i false) (hz : ∀ i, D (f i false) = 0) :
    D (b * ∏ i, f i (decide (i ∈ s))) =
      ∑ i ∈ s, b * ∏ j, f j (decide (j ∈ s.erase i)) := by
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,hb,mul_zero,add_zero,differentiate,← mul_sum]
  congr 1
  refine (sum_subset (subset_univ s) ?_).symm.trans ?_
  · intro i _ hi
    simp [hi,hz]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_prod_erase univ (fun j => f j (decide (j ∈ s.erase i))) (mem_univ i)]
  simp only [hi,decide_true,ho,notMem_erase,decide_false]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp [(mem_erase.mp hj).1]

variable (L R : Derivation ℤ A A) (f : Bool → Bool → A)

/-- Removing either end changes only that flag. An end already removed gives zero. -/
def Ends : Prop :=
  (∀ c, L (f true c) = f false c) ∧ (∀ c, L (f false c) = 0) ∧
  (∀ c, R (f c true) = f c false) ∧ (∀ c, R (f c false) = 0)

def state (b : A) (s t : Finset I) : A :=
  b * ∏ i, f (decide (i ∈ s)) (decide (i ∈ t))

variable {L R f} {b : A}

theorem Ends.step (h : Ends L R f) (hl : L b = 0) (hr : R b = 0) (s t : Finset I) :
    R (L (state f b s t)) = ∑ i ∈ s, ∑ l ∈ t, state f b (s.erase i) (t.erase l) := by
  unfold state
  rw [remove L s (fun i c => f c (decide (i ∈ t))) b hl (fun _ => h.1 _) (fun _ => h.2.1 _),
    map_sum]
  exact sum_congr rfl fun i _ => remove R t (fun j => f (decide (j ∈ s.erase i))) b hr
    (fun _ => h.2.2.1 _) (fun _ => h.2.2.2 _)

variable {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] {d : ℕ}
    (δ : ∀ j : ℕ, V (d+j+d) →ₗ[ℤ] V j) (P : ∀ n, A →ₗ[ℤ] V n)

/-- A comparison of a single symmetric operator on each rank with the two
one-sided derivations gives the whole family of endpoint states. -/
theorem Ends.expansion (h : Ends L R f) (hl : L b = 0) (hr : R b = 0)
    (hp : ∀ j z, δ j (P (d+j+d) z) = P j (R (L z))) (k m n : ℕ) :
    ∃ x : Finset (Fin k) → Finset (Fin k) → ∀ j, V j,
      x univ univ n = P n (b * f true true ^ k) ∧ x ∅ ∅ m = P m (b * f false false ^ k) ∧
      PairRule δ univ univ m x := by
  refine ⟨fun s t j => P j (state f b s t),?_,?_,?_⟩
  · simp [state]
  · simp [state]
  intro s _ t _ _ j _
  rw [hp,h.step hl hr]
  simp only [map_sum]

end Langlands.Endoscopy.ECR.EndpointProduct
