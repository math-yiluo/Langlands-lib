import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.Global.PositiveRealTorusLog
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Quotient coordinates on the positive real scalars -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped NNReal

namespace Langlands.BaseChange.Unitary

open Langlands.Global.PositiveRealTorus Module

variable {I : Type} [Fintype I]

/-- Real scalar logarithms with zero sum. -/
def SimilitudeScalarLogHyperplane (I : Type) [Fintype I] : Submodule ℝ (I → ℝ) :=
  LinearMap.ker (∑ i : I, LinearMap.proj i)

theorem mem_similitudeScalarLogHyperplane (y : I → ℝ) :
    y ∈ SimilitudeScalarLogHyperplane I ↔ ∑ i, y i = 0 := by
  simp [SimilitudeScalarLogHyperplane, LinearMap.sum_apply]

private def logValue (x : ℝ≥0ˣ) : ℝ := Real.log ((x : ℝ≥0) : ℝ)

private theorem logValue_ne_zero (x : ℝ≥0ˣ) : ((x : ℝ≥0) : ℝ) ≠ 0 := by
  exact_mod_cast x.ne_zero

private theorem logValue_mul (x y : ℝ≥0ˣ) : logValue (x * y) = logValue x + logValue y := by
  change Real.log (((x : ℝ≥0) : ℝ) * ((y : ℝ≥0) : ℝ)) = _
  exact Real.log_mul (logValue_ne_zero x) (logValue_ne_zero y)

private theorem continuous_logValue : Continuous logValue := by
  let f : ℝ≥0ˣ → ℝ := fun x => ((x : ℝ≥0) : ℝ)
  have hf : Continuous f := NNReal.continuous_coe.comp Units.continuous_val
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (Real.continuousAt_log (logValue_ne_zero x)).comp (f := f) hf.continuousAt

private def average (I : Type) [Fintype I] : (I → ℝ) →ₗ[ℝ] ℝ :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i : I, LinearMap.proj i

private theorem average_apply (y : I → ℝ) :
    average I y = (∑ i, y i) / Fintype.card I := by
  simp [average, LinearMap.sum_apply, div_eq_mul_inv, mul_comm]

variable [Nonempty I]

private def centerScalarLog (I : Type) [Fintype I] [Nonempty I] :
    (I → ℝ) →ₗ[ℝ] SimilitudeScalarLogHyperplane I :=
  (LinearMap.id - LinearMap.pi fun _ : I => average I).codRestrict _ (fun y => by
    rw [mem_similitudeScalarLogHyperplane]
    change (∑ i : I, (y i - average I y)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, average_apply]
    have h : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_div_cancel₀ _ h, sub_self])

/-- Take the logarithm in each positive real coordinate and subtract their mean. -/
def similitudeScalarLog : SimilitudeArchScalars I →ₜ* Multiplicative (SimilitudeScalarLogHyperplane I) where
  toFun x := Multiplicative.ofAdd (centerScalarLog I (fun i => logValue (x i)))
  map_one' := by
    change centerScalarLog I (fun _ => logValue 1) = 0
    have h : (fun _ : I => logValue 1) = 0 := funext fun _ => by simp [logValue]
    rw [h, map_zero]
  map_mul' x y := by
    change centerScalarLog I (fun i => logValue (x i * y i)) =
      centerScalarLog I (fun i => logValue (x i)) + centerScalarLog I (fun i => logValue (y i))
    rw [← map_add]
    congr 1
    funext i
    exact logValue_mul (x i) (y i)
  continuous_toFun := (centerScalarLog I).continuous_of_finiteDimensional.comp
    (continuous_pi fun i => continuous_logValue.comp (continuous_apply i))

theorem similitudeScalarLog_apply (x : SimilitudeArchScalars I) (i : I) :
    ((similitudeScalarLog x).toAdd : I → ℝ) i =
      Real.log ((x i : ℝ≥0) : ℝ) -
        (∑ j, Real.log ((x j : ℝ≥0) : ℝ)) / Fintype.card I := by
  change logValue (x i) - average I (fun j => logValue (x j)) = _
  rw [average_apply]
  rfl

theorem similitudeScalarLog_surjective : Function.Surjective (similitudeScalarLog (I := I)) := by
  intro y
  refine ⟨fun i => expUnit (y.toAdd.val i), ?_⟩
  change (similitudeScalarLog (fun i => expUnit (y.toAdd.val i))).toAdd = y.toAdd
  apply Subtype.ext
  funext i
  rw [similitudeScalarLog_apply]
  simp only [log_expUnit, (mem_similitudeScalarLogHyperplane y.toAdd.val).mp y.toAdd.property,
    zero_div, sub_zero]

/-- A fixed zero-sum logarithm determines the scalars up to a common factor. -/
theorem similitudeScalarLog_eq_mul {x : SimilitudeArchScalars I}
    {y : SimilitudeScalarLogHyperplane I} (h : (similitudeScalarLog x).toAdd = y) :
    ∃ r : ℝ≥0ˣ, ∀ i, x i = r * expUnit (y.val i) := by
  let t := average I (fun j => logValue (x j))
  refine ⟨expUnit t, fun i => ?_⟩
  have hi : logValue (x i) - t = y.val i := congrArg (fun z => z.val i) h
  have hlog : logValue (x i) = logValue (expUnit t * expUnit (y.val i)) := by
    rw [logValue_mul]
    change logValue (x i) = Real.log _ + Real.log _
    rw [log_expUnit, log_expUnit]
    linarith
  exact (expUnit_log (x i)).symm.trans ((congrArg expUnit hlog).trans (expUnit_log _))

private def circleCoordinate : Multiplicative ℝ →ₜ* Circle where
  toFun x := Circle.exp ((2 * Real.pi) * x.toAdd)
  map_one' := by change Circle.exp (_ * 0) = _; simp
  map_mul' x y := by
    change Circle.exp ((2 * Real.pi) * (x.toAdd + y.toAdd)) = _
    rw [mul_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private theorem circleCoordinate_surjective : Function.Surjective circleCoordinate := by
  intro x
  obtain ⟨r, hr⟩ := Circle.exp_surjective x
  refine ⟨Multiplicative.ofAdd (r / (2 * Real.pi)), ?_⟩
  change Circle.exp ((2 * Real.pi) * (r / (2 * Real.pi))) = x
  rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero), hr]

private theorem circleCoordinate_eq_one {x : ℝ} :
    circleCoordinate (Multiplicative.ofAdd x) = 1 ↔ ∃ z : ℤ, x = z := by
  change Circle.exp ((2 * Real.pi) * x) = 1 ↔ _
  rw [Circle.exp_eq_one]
  constructor
  · rintro ⟨z, hz⟩
    have hπ : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    refine ⟨z, mul_left_cancel₀ hπ ?_⟩
    rwa [mul_comm (2 * Real.pi) (z : ℝ)]
  · rintro ⟨z, rfl⟩
    exact ⟨z, mul_comm _ _⟩

/-- The quotient torus obtained from a real basis of the scalar logarithm
hyperplane, using the lattice of integral combinations of the basis. -/
def similitudeScalarTorus (b : Basis (Fin (Fintype.card I - 1)) ℝ (SimilitudeScalarLogHyperplane I)) :
    SimilitudeArchScalars I →ₜ* SimilitudeArchScalarTorus I where
  toFun x i := circleCoordinate (Multiplicative.ofAdd (b.equivFun (similitudeScalarLog x).toAdd i))
  map_one' := by
    funext i
    simp only [map_one, toAdd_one, map_zero, Pi.zero_apply, ofAdd_zero, Pi.one_apply]
  map_mul' x y := by
    funext i
    simp only [map_mul, toAdd_mul, map_add, Pi.add_apply, ofAdd_add, Pi.mul_apply]
  continuous_toFun := continuous_pi fun i =>
    circleCoordinate.continuous.comp ((continuous_apply i).comp
      (b.equivFun.toLinearMap.continuous_of_finiteDimensional.comp similitudeScalarLog.continuous))

variable (b : Basis (Fin (Fintype.card I - 1)) ℝ (SimilitudeScalarLogHyperplane I))

theorem similitudeScalarTorus_apply (x : SimilitudeArchScalars I)
    (i : Fin (Fintype.card I - 1)) :
    similitudeScalarTorus b x i =
      Circle.exp ((2 * Real.pi) * b.repr (similitudeScalarLog x).toAdd i) := rfl

theorem similitudeScalarTorus_surjective : Function.Surjective (similitudeScalarTorus b) := by
  intro y
  choose x hx using fun i => circleCoordinate_surjective (y i)
  obtain ⟨s, hs⟩ := similitudeScalarLog_surjective
    (Multiplicative.ofAdd (b.equivFun.symm (fun i => (x i).toAdd)))
  refine ⟨s, funext fun i => ?_⟩
  change circleCoordinate (Multiplicative.ofAdd (b.equivFun (similitudeScalarLog s).toAdd i)) = y i
  rw [hs, toAdd_ofAdd, b.equivFun.apply_symm_apply]
  exact hx i

/-- A point in the kernel of the quotient map has an integral combination of
the chosen basis as its centered logarithm. -/
theorem similitudeScalarTorus_log_of_eq_one {x : SimilitudeArchScalars I}
    (h : similitudeScalarTorus b x = 1) :
    ∃ z : Fin (Fintype.card I - 1) → ℤ, (similitudeScalarLog x).toAdd = ∑ i, z i • b i := by
  have hc : ∀ i, ∃ z : ℤ, b.repr (similitudeScalarLog x).toAdd i = z := fun i =>
    circleCoordinate_eq_one.mp (congrFun h i)
  choose z hz using hc
  refine ⟨z, (b.sum_repr _).symm.trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => by rw [hz i, Int.cast_smul_eq_zsmul ℝ]

end Langlands.BaseChange.Unitary
