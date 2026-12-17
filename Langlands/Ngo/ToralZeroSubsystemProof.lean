import Langlands.Ngo.ToralZeroSubsystem
import Langlands.LinearAlgebra.RationalSpan
import Langlands.GroupScheme.Reductive.IntegralWeylVectorProperties
import Mathlib.Algebra.Module.Submodule.Union

/-! # Averaging and moving the zero subsystem to a chamber face -/

noncomputable section

open Langlands.LinearAlgebra.RationalSpan Langlands.IntegralWeylVector
open scoped TensorProduct

namespace Langlands.Ngo

namespace ToralZero

variable {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]
  (P : RootDatum ι X Y)

/-- The subgroup of Weyl elements preserving the values of `t` on the whole lattice. -/
def stabilizer (t : X →+ k) : Subgroup P.weylGroup where
  carrier := {w | ∀ x : X, t (w • x) = t x}
  one_mem' x := by rw [one_smul]
  mul_mem' {a b} ha hb x := by rw [mul_smul, ha, hb]
  inv_mem' {a} ha x := (ha (a⁻¹ • x)).symm.trans (by rw [smul_inv_smul])

/-- Sum over the stabilizer, with multiplicity, to stay in the integral lattice. -/
def orbitSum (t : X →+ k) [Fintype (stabilizer P t)] : X →+ X where
  toFun x := ∑ w : stabilizer P t, w.val • x
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

/-- A vanishing root has zero sum by right translation by its reflection. -/
theorem orbitSum_zero (t : X →+ k) [Fintype (stabilizer P t)] (i : ι)
    (hi : t (P.root i) = 0) [Module.Free ℤ X] :
    orbitSum P t (P.root i) = 0 := by
  let s : stabilizer P t := ⟨⟨_, P.reflection_mem_weylGroup i⟩, by
    intro x
    change t (P.reflection i x) = t x
    rw [RootPairing.reflection_apply, map_sub, map_zsmul, hi, smul_zero, sub_zero]⟩
  have h : orbitSum P t (P.root i) = orbitSum P t (-P.root i) := by
    unfold orbitSum
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun a => ?_
    change a.val • (-P.root i) = (a.val * s.val) • P.root i
    rw [mul_smul, show s.val • P.root i = -P.root i from P.reflection_apply_self i]
  rw [map_neg] at h
  have h₂ : (2 : ℤ) • orbitSum P t (P.root i) = 0 := by
    rw [two_zsmul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h₂).resolve_left (by decide)

/-- Evaluating the sum by `t` multiplies the root value by a unit. -/
theorem orbitSum_ne_zero (hu : IsUnit (Nat.card P.weylGroup : k))
    (t : X →+ k) [Fintype (stabilizer P t)] (i : ι) (hi : t (P.root i) ≠ 0) :
    orbitSum P t (P.root i) ≠ 0 := by
  have hunit : IsUnit (Nat.card (stabilizer P t) : k) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (stabilizer P t).card_subgroup_dvd_card) hu
  rw [Nat.card_eq_fintype_card] at hunit
  have he : t (orbitSum P t (P.root i)) =
      (Fintype.card (stabilizer P t) : k) * t (P.root i) := by
    change t (∑ w : stabilizer P t, w.val • P.root i) = _
    rw [map_sum]
    simp only [show ∀ w : stabilizer P t, t (w.val • P.root i) = t (P.root i) from
      fun w => w.property _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  intro h
  rw [h, map_zero] at he
  exact mul_ne_zero hunit.ne_zero hi he.symm

variable [Finite ι] [Finite P.weylGroup]

/-- A rational functional detecting the same zeros as `t` on roots. -/
theorem rational_form [Module.Free ℤ X] [Module.Finite ℤ X]
    (hu : IsUnit (Nat.card P.weylGroup : k)) (t : X →+ k) :
    ∃ q : X →+ ℚ, ∀ i, t (P.root i) = 0 ↔ q (P.root i) = 0 := by
  classical
  let := Fintype.ofFinite (stabilizer P t)
  let v : {i // t (P.root i) ≠ 0} → ℚ ⊗[ℤ] X :=
    fun i => toRat (orbitSum P t (P.root i.val))
  have hv : ∀ i, v i ≠ 0 := by
    intro i hi
    apply orbitSum_ne_zero P hu t i i.property
    apply toRat_injective (Module.Free.chooseBasis ℤ X).equivFun.toAddEquiv
    exact hi.trans (map_zero toRat).symm
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v hv
  refine ⟨f.toAddMonoidHom.comp (toRat.comp (orbitSum P t)), fun i => ⟨fun hi => ?_, ?_⟩⟩
  · change f (toRat (orbitSum P t (P.root i))) = 0
    rw [orbitSum_zero P t i hi, map_zero, map_zero]
  · exact fun h => by_contra fun hi => hf ⟨i, hi⟩ h

/-- The Weyl action as an additive map for precomposition with functionals. -/
def act (w : P.weylGroup) : X →+ X where
  toFun x := w • x
  map_zero' := smul_zero w
  map_add' _ _ := smul_add w _ _

/-- Maximizing the value on the positive-root sum gives a dominant translate. -/
theorem dominant [P.IsReduced] (b : P.Base) (q : X →+ ℚ) :
    ∃ w : P.weylGroup, ∀ i ∈ b.support, 0 ≤ q (w • P.root i) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite P.weylGroup
  let r := positiveRootSum P b
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ
    (fun w : P.weylGroup => q (w • r)) Finset.univ_nonempty
  refine ⟨w, fun i hi => ?_⟩
  let s : P.weylGroup := ⟨_, P.reflection_mem_weylGroup i⟩
  have h := hw (w * s) (Finset.mem_univ _)
  have hc : P.coroot' i r = 2 := pairing_positiveRootSum_simple P b ⟨i, hi⟩
  change q ((w * s) • r) ≤ q (w • r) at h
  rw [mul_smul, show s • r = P.reflection i r from rfl, RootPairing.reflection_apply,
    hc, two_zsmul, smul_sub, smul_add, map_sub, map_add] at h
  linarith

omit [Finite ι] [Finite P.weylGroup] in
/-- Dominance detects the integral span of the vanishing simple roots. -/
theorem vanishing_iff (b : P.Base) (t : X →+ k) (l : X →+ ℚ)
    (hl : ∀ i ∈ b.support, 0 ≤ l (P.root i))
    (he : ∀ i, t (P.root i) = 0 ↔ l (P.root i) = 0) (i : ι) :
    t (P.root i) = 0 ↔ P.root i ∈
      Submodule.span ℤ (P.root '' {j | j ∈ b.support ∧ t (P.root j) = 0}) := by
  let S := Submodule.span ℤ (P.root '' {j | j ∈ b.support ∧ t (P.root j) = 0})
  constructor
  · intro hi
    obtain ⟨f, _, hr⟩ := b.exists_root_eq_sum_nat_or_neg i
    have hsum : l (∑ j ∈ b.support, f j • P.root j) = 0 := by
      have hz := (he i).mp hi
      rcases hr with h | h
      · rwa [h] at hz
      · rwa [h, map_neg, neg_eq_zero] at hz
    simp only [map_sum, map_nsmul, nsmul_eq_mul] at hsum
    have hmem : (∑ j ∈ b.support, f j • P.root j) ∈ S := by
      refine Submodule.sum_mem S fun j hj => ?_
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => mul_nonneg (Nat.cast_nonneg (f j)) (hl j hj))).mp hsum j hj
      rcases mul_eq_zero.mp hzero with hz | hz
      · rw [Nat.cast_eq_zero.mp hz, zero_smul]
        exact S.zero_mem
      · have hm : P.root j ∈ S := Submodule.subset_span ⟨j, ⟨hj, (he j).mpr hz⟩, rfl⟩
        exact nsmul_mem hm _
    rcases hr with h | h
    · exact h.symm ▸ hmem
    · exact h.symm ▸ S.neg_mem hmem
  · have hs : S ≤ LinearMap.ker t.toIntLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, ⟨_, hj⟩, rfl⟩
      exact hj
    exact fun hi => hs hi

end ToralZero

open ToralZero in
/-- The roots killed by a toral Lie point are Weyl conjugate to a standard subsystem. -/
theorem toralZeroSubsystem : ToralZeroSubsystemStatement := by
  intro k _ ι _ X Y _ _ _ _ P _ _ b hu t
  obtain ⟨q, hq⟩ := rational_form P hu t
  obtain ⟨w, hw⟩ := dominant P b q
  have he : ∀ i, t (w • P.root i) = 0 ↔ q (w • P.root i) = 0 := by
    intro i
    change t (w.val • P.root i) = 0 ↔ q (w.val • P.root i) = 0
    simpa only [RootPairing.Equiv.root_indexEquiv_eq_smul] using hq (w.val.indexEquiv i)
  exact ⟨w, q.comp (act P w), hw, he, vanishing_iff P b (t.comp (act P w))
    (q.comp (act P w)) hw he⟩

end Langlands.Ngo

#print axioms Langlands.Ngo.toralZeroSubsystem
