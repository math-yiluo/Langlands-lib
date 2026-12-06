import Langlands.Representation.Plancherel.LaurentUnitaryCoordinatePowers
import Mathlib.Topology.Algebra.Polynomial

/-! # Cancellation of the unit-circle roots of a polynomial -/

noncomputable section

namespace Langlands.Plancherel

open Polynomial
open scoped Polynomial

/-- The monic product of the linear factors whose roots lie on the unit circle,
with their multiplicities in the given polynomial. -/
def unitCircleRootFactor (b : ℂ[X]) : ℂ[X] := by
  classical
  exact ((b.roots.filter fun a => ‖a‖ = 1).map fun a => X - C a).prod

/-- The nonvanishing locus of a nonzero polynomial is dense on the unit circle. -/
theorem dense_unitCircle_polynomial_ne_zero (b : ℂ[X]) (hb : b ≠ 0) :
    Dense {z : Circle | b.eval (z : ℂ) ≠ 0} := by
  have hfinite : {z : Circle | b.IsRoot (z : ℂ)}.Finite :=
    (finite_setOfPred_isRoot hb).preimage Circle.coe_injective.injOn
  rw [dense_iff_inter_open]
  intro U hU hne
  by_contra h
  apply circle_infinite_of_isOpen hU hne
  refine hfinite.subset fun z hz => ?_
  by_contra hn
  exact h ⟨z, hz, hn⟩

private theorem unitCircleRootFactor_mul_linear (a : Circle) (b : ℂ[X]) (hb : b ≠ 0) :
    unitCircleRootFactor ((X - C (a : ℂ)) * b) =
      (X - C (a : ℂ)) * unitCircleRootFactor b := by
  classical
  unfold unitCircleRootFactor
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hb), roots_X_sub_C,
    Multiset.filter_add, Multiset.filter_singleton, ite_eq_left a.norm_coe]
  simp

private theorem unitCircleRootFactor_eq_one (b : ℂ[X])
    (hn : ∀ a : Circle, b.eval (a : ℂ) ≠ 0) :
    unitCircleRootFactor b = 1 := by
  classical
  unfold unitCircleRootFactor
  have hf : b.roots.filter (fun a => ‖a‖ = 1) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha hnorm
    let z : Circle := ⟨a, mem_sphere_zero_iff_norm.mpr hnorm⟩
    exact hn z (isRoot_of_mem_roots ha)
  rw [hf]
  simp

/-- The denominator factors as its unit-circle root factor times a polynomial
with no root on the unit circle. The same root factor divides every polynomial
numerator bounded in norm by a constant times the denominator on the circle. -/
theorem unitCircleRootFactor_spec (b : ℂ[X]) (hb : b ≠ 0) :
    (∃ b₀ : ℂ[X], b = unitCircleRootFactor b * b₀ ∧
      ∀ a : Circle, b₀.eval (a : ℂ) ≠ 0) ∧
    (∀ (p : ℂ[X]) (c : ℝ), (∀ a : Circle,
      ‖p.eval (a : ℂ)‖ ≤ c * ‖b.eval (a : ℂ)‖) → unitCircleRootFactor b ∣ p) := by
  classical
  induction hdegree : b.natDegree using Nat.strong_induction_on generalizing b with
  | h n ih =>
      by_cases h : ∃ a : Circle, b.eval (a : ℂ) = 0
      · obtain ⟨a, ha⟩ := h
        let r : ℂ[X] := X - C (a : ℂ)
        obtain ⟨b', hb_eq⟩ : r ∣ b := dvd_iff_isRoot.mpr ha
        have hr : r ≠ 0 := X_sub_C_ne_zero _
        have hb' : b' ≠ 0 := by
          rintro rfl
          exact hb (by rw [hb_eq, mul_zero])
        have hlt : b'.natDegree < n := by
          rw [← hdegree, hb_eq, natDegree_mul hr hb', show r.natDegree = 1 from natDegree_X_sub_C _]
          omega
        obtain ⟨⟨b₀, hfactor, hb₀⟩, hdivide⟩ := ih b'.natDegree hlt b' hb' rfl
        have hrootFactor : unitCircleRootFactor b = r * unitCircleRootFactor b' := by
          rw [hb_eq]
          exact unitCircleRootFactor_mul_linear a b' hb'
        refine ⟨⟨b₀, ?_, hb₀⟩, ?_⟩
        · rw [hrootFactor, mul_assoc, ← hfactor, ← hb_eq]
        · intro p c hbound
          have hpa : p.eval (a : ℂ) = 0 := by
            apply norm_eq_zero.mp
            apply le_antisymm _ (norm_nonneg _)
            simpa only [ha, norm_zero, mul_zero] using hbound a
          obtain ⟨p', hp_eq⟩ : r ∣ p := dvd_iff_isRoot.mpr hpa
          have hbound' : ∀ z : Circle, ‖p'.eval (z : ℂ)‖ ≤ c * ‖b'.eval (z : ℂ)‖ := by
            apply norm_le_of_dense (fun z : Circle => p'.eval (z : ℂ))
              (fun z : Circle => b'.eval (z : ℂ))
              (p'.continuous.comp continuous_subtype_val)
              (b'.continuous.comp continuous_subtype_val) _
              (dense_unitCircle_polynomial_ne_zero r hr) c
            intro z hz
            have h := hbound z
            rw [hp_eq, hb_eq, eval_mul, eval_mul, norm_mul, norm_mul] at h
            apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp
            simpa only [mul_assoc, mul_comm, mul_left_comm] using h
          rw [hrootFactor, hp_eq]
          exact mul_dvd_mul_left r (hdivide p' c hbound')
      · have hn (a : Circle) : b.eval (a : ℂ) ≠ 0 := fun ha => h ⟨a, ha⟩
        rw [unitCircleRootFactor_eq_one b hn]
        exact ⟨⟨b, (one_mul b).symm, hn⟩, fun p _ _ => one_dvd p⟩

end Langlands.Plancherel
