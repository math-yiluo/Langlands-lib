import Langlands.Representation.RealReductive.DualTorusLattice
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The difference lattice and fixed points of the dual torus -/

set_option autoImplicit false

noncomputable section

open Multiplicative
open scoped BigOperators Matrix

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι]

/-- The image of `1 - S` in the lattice of integral coordinates. -/
def torusDifferenceLattice (S : Matrix ι ι ℤ) : Submodule ℤ (ι → ℤ) :=
  LinearMap.range (LinearMap.id - S.mulVecLin)

theorem mem_torusDifferenceLattice_iff (S : Matrix ι ι ℤ) (a : ι → ℤ) :
    a ∈ torusDifferenceLattice S ↔ ∃ k, a = k - S *ᵥ k := by
  show (∃ k, k - S *ᵥ k = a) ↔ _
  simp only [eq_comm]

private def rationalCircleCast : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp⟩)

private theorem rationalCircleCast_injective : Function.Injective rationalCircleCast := by
  apply (injective_iff_map_eq_zero rationalCircleCast).mpr
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | _ q =>
    change ((q : ℝ) : AddCircle (1 : ℝ)) = 0 at hx
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hx
    refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨n, ?_⟩
    simp only [zsmul_one] at hn ⊢
    exact_mod_cast hn

private def rationalCircleUnits : Multiplicative (AddCircle (1 : ℚ)) →* ℂˣ :=
  let e : Multiplicative (AddCircle (1 : ℝ)) →* Circle :=
    { toFun := fun x => AddCircle.toCircle x.toAdd
      map_one' := AddCircle.toCircle_zero
      map_mul' := AddCircle.toCircle_add }
  Circle.toUnits.comp (e.comp rationalCircleCast.toMultiplicative)

private theorem rationalCircleUnits_injective : Function.Injective rationalCircleUnits := by
  intro a b h
  apply rationalCircleCast_injective
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  have hval := congrArg (fun z : ℂˣ => (z : ℂ)) h
  change (↑(rationalCircleCast a.toAdd).toCircle : ℂ) =
    ↑(rationalCircleCast b.toAdd).toCircle at hval
  exact hval

private theorem dualTorusEvaluation_basisCoordinates {C : Type*} [CommGroup C] [DecidableEq ι]
    (F : Multiplicative (ι → ℤ) →* C) (a : ι → ℤ) :
    dualTorusEvaluation (fun i => F (ofAdd (Pi.single i (1 : ℤ)))) (ofAdd a) = F (ofAdd a) := by
  change (∏ i, F (ofAdd (Pi.single i (1 : ℤ))) ^ a i) = F (ofAdd a)
  simp_rw [← map_zpow, ← ofAdd_zsmul]
  rw [← map_prod, ← ofAdd_sum]
  simp_rw [← Pi.single_smul', zsmul_one, Finset.univ_sum_single]
  simp only [Int.cast_id]

/-- The fixed points of the dual torus separate the classes modulo `1 - S`. -/
theorem exists_fixed_dual_point_iff_not_mem_torusDifferenceLattice
    (S : Matrix ι ι ℤ) (a : ι → ℤ) :
    (∃ d : ι → ℂˣ, (∀ j, (∏ i, d i ^ S i j) = d j) ∧ dualTorusEvaluation d (ofAdd a) ≠ 1) ↔
      a ∉ torusDifferenceLattice S := by
  constructor
  · rintro ⟨d, hd, hn⟩ ha
    obtain ⟨k, hk⟩ := (mem_torusDifferenceLattice_iff S a).mp ha
    exact not_eq_sub_mulVec_of_fixed_dual_point S d hd a hn k hk
  · intro hn
    classical
    let D := torusDifferenceLattice S
    have hne : D.mkQ a ≠ 0 := hn ∘ (Submodule.Quotient.mk_eq_zero D).mp
    obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
    let F := rationalCircleUnits.comp (c.comp D.mkQ.toAddMonoidHom).toMultiplicative
    let d (i : ι) := F (ofAdd (Pi.single i (1 : ℤ)))
    have hF (x : ι → ℤ) : dualTorusEvaluation d (ofAdd x) = F (ofAdd x) :=
      dualTorusEvaluation_basisCoordinates F x
    have hfixed (x : ι → ℤ) : D.mkQ (S *ᵥ x) = D.mkQ x := by
      apply eq_of_sub_eq_zero
      rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨-x, ?_⟩
      change -x - S *ᵥ (-x) = S *ᵥ x - x
      rw [Matrix.mulVec_neg, neg_sub_neg]
    refine ⟨d, fun j => ?_, fun h => ?_⟩
    · have h := dualTorusEvaluation_mulVec S d (Pi.single j (1 : ℤ))
      rw [hF] at h
      change F (ofAdd (S *ᵥ Pi.single j (1 : ℤ))) = _ at h
      have hFfixed : F (ofAdd (S *ᵥ Pi.single j (1 : ℤ))) = d j :=
        congrArg (fun x => rationalCircleUnits (ofAdd (c x))) (hfixed (Pi.single j 1))
      rw [hFfixed] at h
      change d j = ∏ x, (∏ i, d i ^ S i x) ^ Pi.single (M := fun _ : ι => ℤ) j 1 x at h
      rw [Finset.prod_eq_single j] at h
      · simpa only [Pi.single_eq_same, zpow_one] using h.symm
      · intro x _ hx
        rw [Pi.single_eq_of_ne hx, zpow_zero]
      · simp
    · rw [hF] at h
      exact hc (rationalCircleUnits_injective (h.trans rationalCircleUnits.map_one.symm))

/-- An anti-invariant lattice vector represents a nonzero class modulo `1 - S`
if and only if a fixed dual point evaluates it to `-1`. -/
theorem exists_fixed_dual_point_eval_eq_neg_one_iff
    (S : Matrix ι ι ℤ) (a : ι → ℤ) (ha : S *ᵥ a = -a) :
    (∃ d : ι → ℂˣ, (∀ j, (∏ i, d i ^ S i j) = d j) ∧ dualTorusEvaluation d (ofAdd a) = -1) ↔
      a ∉ torusDifferenceLattice S := by
  rw [← exists_fixed_dual_point_iff_not_mem_torusDifferenceLattice]
  constructor
  · rintro ⟨d, hd, he⟩
    refine ⟨d, hd, fun h => ?_⟩
    have hval := congrArg (fun z : ℂˣ => (z : ℂ)) (he.symm.trans h)
    norm_num at hval
  · rintro ⟨d, hd, hne⟩
    refine ⟨d, hd, ?_⟩
    have he := dualTorusEvaluation_mulVec S d a
    rw [ha, funext hd, ofAdd_neg, map_inv] at he
    have hs : dualTorusEvaluation d (ofAdd a) ^ 2 = 1 ^ 2 := by
      rw [pow_two, one_pow]
      exact (congrArg (fun z => z * dualTorusEvaluation d (ofAdd a)) he.symm).trans
        (inv_mul_cancel _)
    exact (Units.sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left hne

end Langlands.RealReductive
