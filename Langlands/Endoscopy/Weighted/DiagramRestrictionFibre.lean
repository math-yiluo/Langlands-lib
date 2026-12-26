import Langlands.Endoscopy.Weighted.DiagramRootOrbit
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Fibres of restriction to the fixed torus of a based twist -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramCentersProof GroupScheme.BasedBorelExponent Function

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)

/-- The sum over a full period, with repetitions if the orbit is shorter. -/
def fullRoot (T : DiagramTorusMaps D D' E A B) (i : D.I) : D.X :=
  ∑ k ∈ Finset.range T.n, D.datum.root (T.θ.indexEquiv.symm^[k] i)

theorem fullRoot_apply (i : D.I) (y : D.Y) :
    D.datum.toLinearMap (fullRoot T i) y =
      D.datum.root' i (diagramNorm (D := D) T.θ T.n y) := by
  rw [fullRoot, map_sum, LinearMap.sum_apply, diagramNorm, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  clear hk
  change D.datum.root' _ y = _
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, ih, pow_succ', LinearEquiv.mul_apply]
    have e := T.θ.root'_coweightEquiv (T.θ.indexEquiv.symm i)
      ((diagramTwist (D := D) T.θ ^ k) y)
    rw [Equiv.apply_symm_apply] at e
    exact e.symm

theorem restrict_iterate (i : D.I) (k : ℕ) :
    diagramRestriction C (T.θ.indexEquiv^[k] i) = diagramRestriction C i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    refine Eq.trans ?_ ih
    ext y
    have e := T.θ.root'_coweightEquiv (T.θ.indexEquiv^[k] i) (C.g y)
    rw [show T.θ.coweightEquiv.symm (C.g y) = C.g y from g_fixed C y] at e
    exact e

theorem restrict_cycle {i j : D.I} (h : Equiv.Perm.SameCycle T.θ.indexEquiv i j) :
    diagramRestriction C j = diagramRestriction C i := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  exact C.restrict_iterate i k

variable (hb : T.θ.indexEquiv '' D.simple = D.simple)

include hb in
theorem regular_fixed : ∃ y, ∀ i, diagramRestriction C i y ≠ 0 := by
  let := Fintype.ofFinite D.I
  let ν := positiveCorootSum D.datum D.base
  have he : ∀ i, i ∈ D.base.support ↔ T.θ.indexEquiv i ∈ D.base.support := by
    intro i
    change i ∈ D.simple ↔ T.θ.indexEquiv i ∈ D.simple
    nth_rw 2 [← hb]
    exact (T.θ.indexEquiv.injective.mem_set_image).symm
  have hf : diagramTwist (D := D) T.θ ν = ν := by
    apply T.θ.coweightEquiv.injective
    rw [diagramTwist, LinearEquiv.apply_symm_apply]
    exact (positiveCorootSum_coweightMap D.base D.base T.θ he).symm
  obtain ⟨y,hy⟩ := (C.fixed ν).mpr hf
  refine ⟨y,fun i => ?_⟩
  change D.datum.toLinearMap (D.datum.root i) (C.g y) ≠ 0
  rw [hy]
  exact pairing_root_positiveCorootSum_ne_zero D.datum D.base i

include C hb in
theorem fullRoot_ne (i : D.I) : fullRoot T i ≠ 0 := by
  obtain ⟨y,hy⟩ := C.regular_fixed hb
  intro h
  have e := fullRoot_apply (T := T) i (C.g y)
  rw [h,map_zero,LinearMap.zero_apply] at e
  simp only [diagramNorm, twist_pow_fixed (g_fixed C y), Finset.sum_const, Finset.card_range,
    map_nsmul,nsmul_eq_mul] at e
  exact mul_ne_zero (Int.ofNat_ne_zero.mpr T.quotient.positive.ne') (hy i) e.symm

include hb in
theorem positive_pair {i j : D.I} {m : ℕ} (hm : 0 < m)
    (he : ∀ y, diagramRestriction C j y = (m : ℤ) * diagramRestriction C i y) :
    ∃ a b, Equiv.Perm.SameCycle T.θ.indexEquiv i a ∧
      Equiv.Perm.SameCycle T.θ.indexEquiv j b ∧ 0 < D.datum.pairingIn ℤ a b := by
  let := Fintype.ofFinite D.I
  have hmul : fullRoot T j = m • fullRoot T i := by
    apply (LinearMap.IsPerfPair.bijective_left D.datum.toLinearMap).injective
    ext y
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, fullRoot_apply, fullRoot_apply]
    obtain ⟨z,hz⟩ := (C.fixed _).mpr (twist_diagramNorm T.quotient y)
    rw [← hz]
    exact he z
  have hspan : fullRoot T i ∈ D.datum.rootSpan ℤ := by
    exact Submodule.sum_mem _ fun k _ => Submodule.subset_span (Set.mem_range_self _)
  have hp : 0 < D.datum.RootForm (fullRoot T i) (fullRoot T j) := by
    rw [hmul, map_nsmul, nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast hm)
      (D.datum.rootForm_pos_of_ne_zero hspan (C.fullRoot_ne hb i))
  have hc (a : D.I) (k : ℕ) : Equiv.Perm.SameCycle T.θ.indexEquiv a
      (T.θ.indexEquiv.symm^[k] a) := by
    induction k with
    | zero => exact .rfl
    | succ k ih => rw [iterate_succ_apply']; exact Equiv.Perm.sameCycle_symm_apply_right.mpr ih
  by_contra! hn
  apply hp.not_ge
  rw [fullRoot, fullRoot, map_sum D.datum.RootForm, LinearMap.sum_apply]
  refine Finset.sum_nonpos fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_nonpos fun l _ => ?_
  let a := T.θ.indexEquiv.symm^[k] i
  let b := T.θ.indexEquiv.symm^[l] j
  have hn' : D.datum.pairing a b ≤ 0 := by
    rw [← D.datum.algebraMap_pairingIn ℤ]
    exact hn a b (hc i k) (hc j l)
  have hx := (D.datum.posRootForm ℤ).two_mul_apply_root_root a b
  change 2 * D.datum.RootForm (D.datum.root a) (D.datum.root b) =
    D.datum.pairing a b * D.datum.RootForm (D.datum.root b) (D.datum.root b) at hx
  have hneg := mul_nonpos_of_nonpos_of_nonneg hn' (D.datum.zero_le_rootForm (D.datum.root b))
  rw [← hx] at hneg
  exact nonpos_of_mul_nonpos_right hneg (by decide)

include hb in
theorem sameCycle_iff {i j : D.I} :
    Equiv.Perm.SameCycle T.θ.indexEquiv i j ↔ diagramRestriction C i = diagramRestriction C j := by
  refine ⟨fun h => (C.restrict_cycle h).symm, fun e => ?_⟩
  obtain ⟨a,b,ha,hw,hp⟩ := C.positive_pair hb (i := i) (j := j) (m := 1) (by decide)
    (by intro y; simp [e])
  by_cases h : a = b
  · subst b
    exact ha.trans hw.symm
  obtain ⟨c,hc⟩ := D.datum.root_sub_root_mem_of_pairingIn_pos hp h
  obtain ⟨y,hy⟩ := C.regular_fixed hb
  apply (hy c).elim
  change D.datum.toLinearMap (D.datum.root c) (C.g y) = 0
  rw [hc, map_sub, LinearMap.sub_apply]
  change diagramRestriction C a y - diagramRestriction C b y = 0
  rw [C.restrict_cycle ha,C.restrict_cycle hw,e,sub_self]

include hb in
theorem period_eq {i j : D.I} (e : diagramRestriction C i = diagramRestriction C j) :
    minimalPeriod T.θ.indexEquiv j = minimalPeriod T.θ.indexEquiv i := by
  obtain ⟨k,rfl⟩ := ((C.sameCycle_iff hb).mpr e).exists_nat_pow_eq
  exact minimalPeriod_apply_iterate (T.θ.indexEquiv.injective.mem_periodicPts i) k

open scoped Classical
variable [Fintype D.I]

include hb in
@[to_additive fibre_sum]
theorem fibre_product {U : Type*} [CommMonoid U] (f : D.I → U) (i : D.I) :
    (∏ j with diagramRestriction C j = diagramRestriction C i, f j) =
      ∏ k ∈ Finset.range (minimalPeriod T.θ.indexEquiv i), f (T.θ.indexEquiv^[k] i) := by
  symm
  refine Finset.prod_bij (fun k _ => T.θ.indexEquiv^[k] i) ?_ ?_ ?_ (by intros; rfl)
  · intro k _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.restrict_iterate i k⟩
  · intro a ha b hbk e
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hbk)).mp e
  · intro j hj
    have h := (C.sameCycle_iff hb).mpr (Finset.mem_filter.mp hj).2.symm
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    exact ⟨k % minimalPeriod T.θ.indexEquiv i, Finset.mem_range.mpr
      (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts
        (T.θ.indexEquiv.injective.mem_periodicPts i))), iterate_mod_minimalPeriod_eq.trans hk⟩

end Langlands.Endoscopy.Weighted.DiagramAmbient
