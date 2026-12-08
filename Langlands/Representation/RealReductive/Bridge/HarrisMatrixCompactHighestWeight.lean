import Langlands.Representation.RealReductive.Bridge.HarrisDiscreteSeriesLowestKTypeStatement

/-! # Compact highest weights in the Harris matrix Lie algebra -/

noncomputable section

open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.FiniteVectors
open scoped Classical

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u h

variable {n : ℕ} {I : Type u} [DecidableEq I]

local notation "E" => harrisRootVector (n := n) (I := I)
local notation "J" => signatureMatrix n (n - 1)

theorem harrisRootVector_entry (i j : I) (a b p q : Fin n) :
    (E i a b).matrices j p q = if j = i ∧ p = a ∧ q = b then 1 else 0 := by
  change ((Pi.single i (Matrix.single a b 1)) : I → Matrix (Fin n) (Fin n) ℂ) j p q = _
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Matrix.single_apply]
    simp [eq_comm]
  · simp [h]

omit [DecidableEq I] in
theorem mem_harrisUnitaryCompactLie_iff_entries (d : I) (X : HarrisUnitaryLieAlgebra n I) :
    X ∈ harrisUnitaryCompactLie n I d ↔
      ∀ a b, J a a ≠ J b b → X.matrices d a b = 0 := by
  change X.matrices d * J = J * X.matrices d ↔ _
  have h (a b : Fin n) :
      (X.matrices d * J) a b = X.matrices d a b * J b b ∧
      (J * X.matrices d) a b = J a a * X.matrices d a b := by
    simp [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  constructor
  · intro hm a b hab
    by_contra hx
    have he := congrFun (congrFun hm a) b
    rw [(h a b).1, (h a b).2, mul_comm (J a a)] at he
    exact hab (mul_left_cancel₀ hx he.symm)
  · intro hm
    ext a b
    rw [(h a b).1, (h a b).2]
    by_cases hab : J a a = J b b
    · rw [hab, mul_comm]
    · rw [hm a b hab, zero_mul, mul_zero]

theorem harrisRootVector_mem_compactLie_iff (d i : I) (a b : Fin n) :
    E i a b ∈ harrisUnitaryCompactLie n I d ↔ i ≠ d ∨ J a a = J b b := by
  rw [mem_harrisUnitaryCompactLie_iff_entries]
  constructor
  · intro h
    by_cases hi : i = d
    · subst i
      refine Or.inr (by_contra fun hab => ?_)
      have he := h a b hab
      simp [harrisRootVector_entry] at he
    · exact Or.inl hi
  · intro h p q hpq
    have htest : ¬ (d = i ∧ p = a ∧ q = b) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact h.elim (fun h => h rfl) hpq
    simp [harrisRootVector_entry, htest]

theorem harrisPositiveNoncompactRootSum_of_ne (d : I) (c : I → Fin n → ℤ)
    {i : I} (hi : i ≠ d) (j : Fin n) :
    harrisPositiveNoncompactRootSum d c i j = 0 := by
  simp [harrisPositiveNoncompactRootSum, harrisRootVector_mem_compactLie_iff, hi]

theorem harrisPositiveNoncompactRootSum_distinguished (d : I) (c : I → Fin n → ℤ)
    (j : Fin n) :
    harrisPositiveNoncompactRootSum d c d j =
      harrisPositiveNoncompactRootSum () (fun _ : Unit => c d) () j := by
  simp [harrisPositiveNoncompactRootSum, harrisRootVector_mem_compactLie_iff]

variable [Fintype I] {V : Type h} [AddCommGroup V] [Module ℂ V]
  (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Vectors of diagonal weight `wt` killed by each compact root vector positive on `c`. -/
def harrisMatrixCompactHighestWeightSpace (d : I) (c : I → Fin n → ℤ) (wt : I → Fin n → ℂ) :
    Submodule ℂ V where
  carrier := {x | (∀ i a b, c i b < c i a → E i a b ∈ harrisUnitaryCompactLie n I d →
      π (E i a b) x = 0) ∧
    ∀ i a, π (E i a a) x = wt i a • x}
  zero_mem' := ⟨fun _ _ _ _ _ => map_zero _, fun _ _ => by rw [map_zero, smul_zero]⟩
  add_mem' := fun {x y} hx hy =>
    ⟨fun i a b hab hk => by rw [map_add, hx.1 i a b hab hk, hy.1 i a b hab hk, add_zero],
      fun i a => by rw [map_add, hx.2 i a, hy.2 i a, smul_add]⟩
  smul_mem' := fun r x hx =>
    ⟨fun i a b hab hk => by rw [map_smul, hx.1 i a b hab hk, smul_zero],
      fun i a => by rw [map_smul, hx.2 i a, smul_comm]⟩

private theorem harris_lie_eq_sum_rootVector (X : HarrisUnitaryLieAlgebra n I) :
    X = ∑ i, ∑ a, ∑ b, X.matrices i a b • E i a b := by
  apply HarrisUnitaryLieAlgebra.ext
  funext j
  ext p q
  change X.matrices j p q =
    (∑ i, ∑ a, ∑ b, X.matrices i a b • (E i a b).matrices :
      I → Matrix (Fin n) (Fin n) ℂ) j p q
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    harrisRootVector_entry]
  simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Testing the compact positive and diagonal Lie subspaces is equivalent to testing
their matrix-unit bases. -/
theorem mem_harrisMatrixCompactHighestWeightSpace_iff (d : I)
    (c : I → Fin n → ℤ) (wt : I → Fin n → ℂ) (x : V) :
    x ∈ harrisMatrixCompactHighestWeightSpace π d c wt ↔
      (∀ X : HarrisUnitaryLieAlgebra n I, X ∈ harrisUnitaryCompactLie n I d →
        (∀ i a b, c i a ≤ c i b → X.matrices i a b = 0) → π X x = 0) ∧
      ∀ X : HarrisUnitaryLieAlgebra n I, (∀ i a b, a ≠ b → X.matrices i a b = 0) →
        π X x = (∑ i, ∑ a, wt i a * X.matrices i a a) • x := by
  constructor
  · intro hx
    refine ⟨fun X hK hX => ?_, fun X hX => ?_⟩
    · rw [harris_lie_eq_sum_rootVector X]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      by_cases he : X.matrices i a b = 0
      · rw [he, zero_smul]
      · have hab : c i b < c i a := lt_of_not_ge (fun h => he (hX i a b h))
        have hE : E i a b ∈ harrisUnitaryCompactLie n I d := by
          rw [harrisRootVector_mem_compactLie_iff]
          by_cases hi : i = d
          · subst i
            exact Or.inr (by_contra fun h =>
              he ((mem_harrisUnitaryCompactLie_iff_entries d X).mp hK a b h))
          · exact Or.inl hi
        rw [hx.1 i a b hab hE, smul_zero]
    · conv_lhs => rw [harris_lie_eq_sum_rootVector X]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [hx.2 i a, smul_smul, mul_comm]
      · intro b _ hba
        rw [hX i a b hba.symm, zero_smul]
      · simp
  · intro hx
    refine ⟨fun i a b hab hk => hx.1 _ hk ?_, fun i a => ?_⟩
    · intro j p q hpq
      have htest : ¬ (j = i ∧ p = a ∧ q = b) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact (not_le_of_gt hab) hpq
      simp [harrisRootVector_entry, htest]
    · have h := hx.2 (E i a a) fun j p q hpq => by
        have htest : ¬ (j = i ∧ p = a ∧ q = a) := by
          rintro ⟨rfl, rfl, rfl⟩
          exact hpq rfl
        simp [harrisRootVector_entry, htest]
      simpa only [harrisRootVector_entry, and_self, mul_ite, mul_one, mul_zero, ite_and,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] using h

end Langlands.RealReductive.Bridge
