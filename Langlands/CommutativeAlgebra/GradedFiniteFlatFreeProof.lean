import Langlands.CommutativeAlgebra.GradedFiniteFlatFree
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Minimal homogeneous generators of a finite flat polynomial algebra -/

set_option autoImplicit false

open MvPolynomial Submodule

namespace Langlands.CommutativeAlgebra
namespace GradedFiniteFlat

private theorem independent {A S k ι : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup S] [Module A S] [Module.Flat A S] [Field k] [Fintype ι]
    (v : ι → S) (hspan : ⊤ ≤ span A (Set.range v)) (φ : A →+* k)
    (hmin : ∀ c : ι → A, (∑ i, c i • v i) = 0 → ∀ i, φ (c i) = 0) :
    LinearIndependent A v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  obtain ⟨n, a, y, hv, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hf
  choose b hb using fun j => (Submodule.mem_span_range_iff_exists_fun A).mp
    (show y j ∈ span A (Set.range v) from hspan (mem_top))
  let M : Matrix ι ι A := Matrix.of fun i j => ∑ l, a i l * b l j
  have hv' (i) : (∑ j, M i j • v j) = v i := by
    simp only [M, Matrix.of_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, hb, ← hv]
  have hM : φ.mapMatrix M = 1 := by
    ext i j
    have h := hmin (fun l => M i l - if i = l then 1 else 0) (by
      simp [sub_smul, ite_smul, Finset.sum_sub_distrib, hv']) j
    rw [map_sub, sub_eq_zero] at h
    simpa [Matrix.one_apply] using h
  have hdet : M.det ≠ 0 := by
    intro h
    have hh := φ.map_det M
    rw [hM, h, map_zero, Matrix.det_one] at hh
    exact zero_ne_one hh
  have heq : Matrix.vecMul f M = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ha, zero_mul, Finset.sum_const_zero]
    rfl
  exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet heq) i

variable {k S σ : Type*} [Field k] [CommRing S] [Algebra k S]
  (e : S ≃ₐ[k] MvPolynomial σ k) (A : Subalgebra k S)

private theorem exists_minimal [Module.Finite A S] :
    ∃ t : Finset S, (∀ x ∈ t, ∃ d, (e x).IsHomogeneous d) ∧ ⊤ ≤ span A (t : Set S) ∧
      ∀ x ∈ t, x ∉ span A ((t : Set S) \ {x}) := by
  classical
  let H : Set S := {x | ∃ d, (e x).IsHomogeneous d}
  have hall : ⊤ ≤ span A H := by
    intro x _
    have hx := congrArg e.symm (sum_homogeneousComponent (e x))
    rw [map_sum, e.symm_apply_apply] at hx
    rw [← hx]
    apply Submodule.sum_mem
    intro i _
    apply subset_span
    refine ⟨i, ?_⟩
    rw [e.apply_symm_apply]
    exact homogeneousComponent_isHomogeneous _ _
  let T : Set (Finset S) := {t | (t : Set S) ⊆ H ∧ ⊤ ≤ span A (t : Set S)}
  have hT : T.Nonempty := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := S)
    obtain ⟨t, ht, h⟩ := subset_span_finite_of_subset_span
      (s := H) (t := s) (R := A) (fun _ _ => hall mem_top)
    exact ⟨t, ht, hs ▸ span_le.mpr h⟩
  obtain ⟨t, ⟨ht,hs⟩, hmin⟩ := (measure Finset.card).wf.has_min T hT
  refine ⟨t, fun _ hx => ht hx, hs, ?_⟩
  intro x hx he
  apply hmin (t.erase x) _ (Finset.card_erase_lt_of_mem hx)
  refine ⟨fun _ hy => ht (Finset.mem_of_mem_erase hy), hs.trans (span_le.mpr ?_)⟩
  intro y hy
  by_cases h : y = x
  · rw [h, Finset.coe_erase]
    exact he
  · exact subset_span (Finset.mem_erase.mpr ⟨h,hy⟩)

private theorem component_mul (p q : MvPolynomial σ k) {j : ℕ} (hq : q.IsHomogeneous j) (d : ℕ) :
    homogeneousComponent d (p * q) =
      if j ≤ d then homogeneousComponent (d - j) p * q else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [homogeneousComponent_of_mem ((isHomogeneous_monomial a rfl).mul hq),
      homogeneousComponent_of_mem (isHomogeneous_monomial a rfl)]
    split_ifs <;> first | rfl | omega
  | add p q h₁ h₂ =>
    rw [add_mul, map_add, h₁, h₂, map_add]
    split <;> simp [add_mul]

private theorem rel_constant
    (hA : ∀ (a : A) (d : ℕ), e.symm (homogeneousComponent d (e a.val)) ∈ A)
    (t : Finset S) (ht : ∀ x ∈ t, ∃ d, (e x).IsHomogeneous d)
    (hmin : ∀ x ∈ t, x ∉ span A ((t : Set S) \ {x}))
    (c : t → A) (hc : (∑ i, c i • (i.val : S)) = 0) (i : t) :
    constantCoeff (e (c i).val) = 0 := by
  classical
  obtain ⟨d, hd⟩ := ht _ i.property
  let N := span A ((t : Set S) \ {i.val})
  let p := fun j : t => e.symm (homogeneousComponent d (e (c j).val * e j.val))
  have hp : ∑ j, p j = 0 := by
    have h := congrArg (fun x => e.symm (homogeneousComponent d (e x))) hc
    simpa only [p, Subalgebra.smul_def, smul_eq_mul, map_zero, map_sum, map_mul] using h
  have hm : p i ∈ N := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hp
    rw [eq_neg_of_add_eq_zero_left hp]
    apply N.neg_mem
    apply N.sum_mem
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    obtain ⟨l, hl⟩ := ht _ j.property
    unfold p
    rw [component_mul _ _ hl]
    split
    · rw [map_mul, e.symm_apply_apply]
      exact N.smul_mem (⟨_, hA (c j) (d - l)⟩ : A) (subset_span (show (j.val : S) ∈
        (t : Set S) \ {i.val} from ⟨j.property, fun h => hne (Subtype.ext h)⟩))
    · rw [map_zero]; exact N.zero_mem
  have hi : p i = constantCoeff (e (c i).val) • i.val := by
    apply e.injective
    unfold p
    rw [e.apply_symm_apply, component_mul _ _ hd, ite_eq_left le_rfl, Nat.sub_self,
      homogeneousComponent_zero, map_smul, constantCoeff_eq, Algebra.smul_def]
    rfl
  rw [hi] at hm
  by_contra h
  exact hmin _ i.property ((N.smul_mem_iff h).mp hm)

end GradedFiniteFlat

open GradedFiniteFlat

theorem gradedFiniteFlatFree : GradedFiniteFlatFreeStatement := by
  classical
  intro k _ S _ _ σ e A hA _ _
  have : IsDomain S := e.injective.isDomain e
  obtain ⟨t, ht, hs, hmin⟩ := exists_minimal e A
  let v : t → S := Subtype.val
  have hv : ⊤ ≤ span A (Set.range v) := by simpa [v] using hs
  let φ : A →+* k := constantCoeff.comp (e.toAlgHom.comp A.val).toRingHom
  have hlin := independent v hv φ (rel_constant e A hA t ht hmin)
  refine ⟨_, (Module.Basis.mk hlin hv).reindex (Fintype.equivFin t), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact ht _ ((Fintype.equivFin t).symm i).property

end Langlands.CommutativeAlgebra
