import Langlands.Endoscopy.Weighted.StableMeasure

/-! # Homogeneity of weighted Lie sums under centralizer measure scaling -/

namespace Langlands.Endoscopy.Weighted

open MeasureTheory
open scoped NNReal

universe u v w i j k s t

/-- The quotient measure contributes the same reciprocal to each normalized class term. -/
theorem LieSumData.value_scale {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : LieSumData.{u,v,w,i,j,k} F) (m n : D.Measures)
    {a : ℝ≥0} (ha : 0 < a) (h : ∀ c, n.dt c = a • m.dt c) (weight : D.C → ℂ) :
    D.value n weight = (a : ℂ)⁻¹ * D.value m weight := by
  simp only [LieSumData.value, lieClassSum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold weightedLieIntegral arthurIntegral
  rw [D.quotient_scale m n ha h c, integral_smul_nnreal_measure, NNReal.smul_def,
    Complex.real_smul, NNReal.coe_inv, Complex.ofReal_inv]
  ac_rfl

/-- A common scalar on the input values factors out of every stable subtraction. -/
theorem StableTower.stable_scale {α : Type s} (T : StableTower.{s,t} α)
    {J K : α → ℂ} {r : ℂ} (h : ∀ i, J i = r * K i) (i : α) :
    T.stable J i = r * T.stable K i := by
  induction i using (measure T.dim).wf.induction with
  | h i ih =>
    rw [T.stable_eq J i, T.stable_eq K i, h i, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih _ (T.decrease i s), mul_left_comm]

/-- Rescaling the centralizer Haar measures multiplies the class sums and their
stable values by the inverse scalar. -/
theorem stableMeasure : StableMeasureStatement.{u,v,w,i,j,k,s,t} := by
  intro F _ _ _ _ a ha
  constructor
  · exact fun D m n h => D.value_scale m n ha h
  · intro α T data m n h i
    unfold LieSumData.stableValue
    exact T.stable_scale (fun j => (data j).value_scale (m j) (n j) ha (h j) (fun _ => 1)) i

end Langlands.Endoscopy.Weighted
