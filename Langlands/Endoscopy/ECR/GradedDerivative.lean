import Langlands.Endoscopy.Packet.DividedTransfer
import Mathlib.Algebra.DirectSum.Module

/-! # Divided derivatives on a direct sum over ranks -/

noncomputable section
namespace Langlands.Endoscopy.ECR.GradedDerivative
open Packet DirectSum
universe v
variable {V : ℕ → Type v} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {d : ℕ} (D : ∀ m : ℕ, V (d+m+d) →ₗ[ℂ] V m)

private def lower {n : ℕ} (m : ℕ) (h : n = d+m+d) : V n →ₗ[ℂ] ⨁ i, V i :=
  h.symm ▸ ((lof ℂ ℕ V m).comp (D m))

/-- The derivative acts separately on every rank and is zero below the first cut. -/
def operator : Module.End ℂ (⨁ i, V i) :=
  DirectSum.toModule ℂ ℕ _ (fun n =>
    if h : 2*d ≤ n then lower D (n-2*d) (by omega) else 0)

private theorem lower_eq (m j : ℕ) (hj : d+m+d = d+j+d) :
    lower D j hj = (lof ℂ ℕ V m).comp (D m) := by
  have : j = m := by omega
  subst j
  rfl

@[simp] theorem operator_lof (m : ℕ) (x : V (d+m+d)) :
    operator D (lof ℂ ℕ V (d+m+d) x) = lof ℂ ℕ V m (D m x) := by
  rw [operator,toModule_lof,dite_eq_left (by omega),lower_eq]
  rfl

theorem operator_low {n : ℕ} (hn : n < 2*d) (x : V n) :
    operator D (lof ℂ ℕ V n x) = 0 := by
  rw [operator,toModule_lof,dite_eq_right (not_le.mpr hn)]
  rfl

theorem divided_succ (k m : ℕ) (x : V (d+m+d)) :
    divided (operator D) (k+1) (lof ℂ ℕ V (d+m+d) x) =
      ((k+1 : ℕ) : ℂ)⁻¹ • divided (operator D) k (lof ℂ ℕ V m (D m x)) := by
  rw [divided,divided,LinearMap.smul_apply,LinearMap.smul_apply,pow_succ,
    Module.End.mul_apply,operator_lof,smul_smul,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,
    mul_comm]

/-- In the range where the cut exists the entire divided power lies in one summand. -/
theorem divided_rank (k m : ℕ) {n : ℕ} (hn : n = m + 2*d*k) (x : V n) :
    ∃ y : V m, divided (operator D) k (lof ℂ ℕ V n x) = lof ℂ ℕ V m y := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at hn
    subst n
    exact ⟨x,by simp⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hn
    have he : n = d+(m+2*d*k)+d := by omega
    subst he
    rw [divided_succ]
    obtain ⟨y,hy⟩ := ih rfl (D _ x)
    exact ⟨((k+1 : ℕ) : ℂ)⁻¹ • y,by rw [hy,← map_smul]⟩

/-- The divided derivative with its target rank specified. -/
def toRank (k m n : ℕ) : V n →ₗ[ℂ] V m :=
  (component ℂ ℕ V m).comp ((divided (operator D) k).comp (lof ℂ ℕ V n))

theorem lof_toRank (k m : ℕ) {n : ℕ} (hn : n = m + 2*d*k) (x : V n) :
    lof ℂ ℕ V m (toRank D k m n x) = divided (operator D) k (lof ℂ ℕ V n x) := by
  obtain ⟨y,hy⟩ := divided_rank D k m hn x
  rw [toRank,LinearMap.comp_apply,LinearMap.comp_apply,hy,component.lof_self]

theorem toRank_succ (k m j : ℕ) (x : V (d+j+d)) :
    toRank D (k+1) m (d+j+d) x = ((k+1 : ℕ) : ℂ)⁻¹ • toRank D k m j (D j x) := by
  rw [toRank,LinearMap.comp_apply,LinearMap.comp_apply,divided_succ,map_smul]
  rfl

/-- All orders beyond the available rank vanish. -/
theorem divided_above (k : ℕ) {n : ℕ} (hn : n < 2*d*k) (x : V n) :
    divided (operator D) k (lof ℂ ℕ V n x) = 0 := by
  induction k generalizing n with
  | zero => simp at hn
  | succ k ih =>
    by_cases h : n < 2*d
    · rw [divided,LinearMap.smul_apply,pow_succ,Module.End.mul_apply,
        operator_low D h,map_zero,smul_zero]
    · rw [Nat.mul_succ] at hn
      obtain ⟨m,hm⟩ : ∃ m, n = d+m+d := ⟨n-2*d,by omega⟩
      subst n
      rw [divided_succ,ih (by omega),smul_zero]

theorem toRank_zero (k m n : ℕ) (h : n ≠ m + 2*d*k) : toRank D k m n = 0 := by
  apply LinearMap.ext
  intro x
  rw [toRank,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.zero_apply]
  by_cases hn : n < 2*d*k
  · rw [divided_above D k hn,map_zero]
  obtain ⟨y,hy⟩ := divided_rank D k (n-2*d*k) (by omega : n = _) x
  rw [hy,component.of,dite_eq_right (by omega)]

/-- Finite support gives a common vanishing bound even for sums of distinct ranks. -/
theorem eventually_zero (hd : 0 < d) (x : ⨁ i, V i) :
    ∃ b : ℕ, ∀ k > b, divided (operator D) k x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, fun _ _ => map_zero _⟩
  | of n x =>
    refine ⟨n,fun k hk => divided_above D k ?_ x⟩
    exact lt_of_lt_of_le hk (Nat.le_mul_of_pos_left _ (by omega))
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨max a b, fun k hk => ?_⟩
    rw [map_add,ha k (by omega),hb k (by omega),zero_add]

end Langlands.Endoscopy.ECR.GradedDerivative
