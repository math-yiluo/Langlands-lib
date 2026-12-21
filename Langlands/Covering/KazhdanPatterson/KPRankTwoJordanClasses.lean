import Langlands.Covering.KazhdanPatterson.KPRankTwoScalarClasses
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitSupport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Global JacquetLanglands
open GeneralLinear (scalar)
open scoped Classical

variable {K : Type} [Field K]
local notation "G" => RationalGL K 2
local notation "D" => ConjClasses (RationalGL K 2)

/-- A representative of the nontrivial Jordan class with eigenvalue `a`. -/
def jordanElement (a : Kˣ) : G := scalar a * splitShear 1

/-- The class of the scalar multiple of the standard nontrivial upper unipotent. -/
def jordanClass (a : Kˣ) : D := ConjClasses.mk (jordanElement a)

theorem jordanElement_val (a : Kˣ) : (jordanElement a).val = !![(a : K),a;0,a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jordanElement,Matrix.GeneralLinearGroup.coe_scalar,splitShear,Matrix.mul_apply,Fin.sum_univ_two]

theorem jordanClass_not_scalar (a : Kˣ) : jordanClass a ∉ Set.range scalarClass := by
  rintro ⟨b,h⟩
  have he : jordanElement a = scalar b := mk_eq_scalarClass.mp h.symm
  have h01 := congrArg (fun g : G => g.val 0 1) he
  simp [jordanElement_val,Matrix.GeneralLinearGroup.coe_scalar] at h01

open _root_.Polynomial in
theorem det_trace_of_singular (g : G) (hg : ¬ IsRegularSemisimple g) :
    4 * g.val.det = g.val.trace ^ 2 := by
  by_contra h
  let d := 4 * g.val.det - g.val.trace ^ 2
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  apply hg
  change g.val.charpoly.Separable
  rw [Matrix.charpoly_fin_two]
  refine ⟨C d⁻¹ * 4, -C d⁻¹ * (2 * X - C g.val.trace), ?_⟩
  have he : C d⁻¹ * C d = 1 := by rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  rw [show C d = 4 * C g.val.det - C g.val.trace ^ 2 by simp [d, C_ofNat]] at he
  simp [derivative_pow, C_ofNat]
  linear_combination he

theorem jordanClass_singular (a : Kˣ) : ¬ IsRegularClass (jordanClass a) := by
  intro hr
  have h := (isRegularClass_mk (jordanElement a)).mp hr
  obtain ⟨hu,he⟩ := BaseChange.det_ordinaryWeylDifferential _ h
  apply hu.ne_zero
  rw [he, BaseChange.weylDiscriminant_fin_two]
  apply sub_eq_zero.mpr
  apply (eq_div_iff (Matrix.GeneralLinearGroup.det_ne_zero _)).mpr
  rw [jordanElement_val,Matrix.det_fin_two,Matrix.trace_fin_two]
  simp
  ring

variable [CharZero K]

theorem jordanClass_injective : Function.Injective (jordanClass (K := K)) := by
  intro a b h
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have ht := congrArg (fun x : G => x.val.trace) hg
  simp only [Units.val_mul,Matrix.trace_units_conj,jordanElement_val,Matrix.trace_fin_two] at ht
  apply Units.ext
  change (a : K) + a = (b : K) + b at ht
  linear_combination ht / 2

omit [CharZero K] in
private theorem class_eq_of_intertwiner (g : G) (a : Kˣ) (P : Matrix (Fin 2) (Fin 2) K)
    (hp : P.det ≠ 0) (he : g.val * P = P * (jordanElement a).val) :
    ConjClasses.mk g = jordanClass a := by
  let p := Matrix.GeneralLinearGroup.mkOfDetNeZero P hp
  have hm : g * p = p * jordanElement a := Units.ext he
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
    ⟨p,by rw [← hm,mul_inv_cancel_right]⟩)).symm

/-- A nonscalar singular class is determined by its repeated eigenvalue. -/
theorem exists_jordanClass {d : D} (hs : ¬ IsRegularClass d) (hn : d ∉ Set.range scalarClass) :
    ∃ a : Kˣ, jordanClass a = d := by
  obtain ⟨g,rfl⟩ := ConjClasses.exists_rep d
  have hd := det_trace_of_singular g (fun h => hs ((isRegularClass_mk g).mpr h))
  have hdet : (g.val.trace / 2) ^ 2 = g.val.det := by linear_combination -hd / 4
  have ha : g.val.trace / 2 ≠ 0 := fun h => g.det_ne_zero (by rw [← hdet,h]; norm_num)
  let a := Units.mk0 _ ha
  have ht : g.val 0 0 + g.val 1 1 = 2 * a.val := by
    change _ = 2 * (g.val.trace / 2)
    rw [Matrix.trace_fin_two]; ring
  have hm : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = a.val ^ 2 := by
    rw [← Matrix.det_fin_two]; exact hdet.symm
  refine ⟨a,Eq.symm ?_⟩
  by_cases h₁ : g.val 1 0 = 0
  · by_cases h₂ : g.val 0 1 = 0
    · have h₀ : g.val 0 0 = a.val := by
        apply sub_eq_zero.mp
        apply sq_eq_zero_iff.mp
        rw [h₁,mul_zero,sub_zero] at hm
        linear_combination g.val 0 0 * ht - hm
      have h₃ : g.val 1 1 = a.val := by linear_combination ht - h₀
      exfalso
      apply hn
      refine ⟨a, (mk_eq_scalarClass.mpr ?_).symm⟩
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar,h₀,h₁,h₂,h₃]
    refine class_eq_of_intertwiner g a !![g.val 0 1,0;g.val 1 1 - a.val,a.val] ?_ ?_
    · simpa [Matrix.det_fin_two] using mul_ne_zero h₂ a.ne_zero
    rw [jordanElement_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination g.val 0 1 * ht
    · linear_combination g.val 1 1 * ht - hm
    · ring
  refine class_eq_of_intertwiner g a !![g.val 0 0 - a.val,a.val;g.val 1 0,0] ?_ ?_
  · simpa [Matrix.det_fin_two] using mul_ne_zero a.ne_zero h₁
  rw [jordanElement_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination g.val 0 0 * ht - hm
  · ring
  · linear_combination g.val 1 0 * ht

end Langlands.KazhdanPatterson.RankTwoMoments
