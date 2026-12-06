import Langlands.Algebra.RankOneMatrixLeviProjection
import Langlands.Shimura.PEL.HarrisRealParabolicLog

/-! # The real weight-zero projection in the Harris algebra -/

noncomputable section

open NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "Places" => E →+* ℝ
local notation "place" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "τ" => AlgebraInvolution.baseChange σ ℝ
local notation "e" => D.realMatrixEquiv C
local notation "X" => harrisRealSplitGenerator D C
local notation "W" => harrisRealWittEvaluation D C

private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B

private def splitAd : Module.End ℝ B :=
  LinearMap.mulLeft ℝ (X : B) - LinearMap.mulRight ℝ (X : B)

private theorem splitAd_apply (U : B) : splitAd D C U = (X : B) * U - U * (X : B) := rfl

private theorem split_chart (i : Places) :
    e (X : B) i = Pi.single (M := fun _ : Places => Mat) place
      (wittConjugation hab (splitElement a b)) i := by
  have h := congrArg (fun Z : D.complexLieAlgebra => (D.complexLieChartEquiv C Z).matrices i)
    (harrisRealSplitGenerator_complex D C)
  simpa only [D.complexLieChartEquiv_tmul C, one_smul, HarrisLieAlgebra.matrices_mk,
    CentralSimpleUnitaryData.harrisActualWittLie, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    LieEquiv.apply_symm_apply, harrisWittLie_matrices] using h

private theorem splitAd_witt (U : B) :
    W (splitAd D C U) = ⁅splitElement a b, W U⁆ := by
  have hx : W (X : B) = splitElement a b := by
    rw [harrisRealWittEvaluation_apply, split_chart D C place, Pi.single_eq_same,
      AlgEquiv.symm_apply_apply]
  rw [splitAd_apply, map_sub, map_mul, map_mul, hx, Ring.lie_def]

private theorem splitAd_other (U : B) (i : Places) (hi : i ≠ place) :
    e (splitAd D C U) i = 0 := by
  simp only [splitAd_apply, map_sub, map_mul, Pi.sub_apply, Pi.mul_apply, split_chart D C i,
    Pi.single_eq_of_ne hi, zero_mul, mul_zero, sub_zero]

private theorem real_eq_of_coords {U V : B} (hw : W U = W V)
    (ho : ∀ i : Places, i ≠ place → e U i = e V i) : U = V := by
  apply (e).injective
  funext i
  by_cases hi : i = place
  · subst i
    exact (wittConjugation hab).symm.injective hw
  · exact ho i hi

/-- The projection onto weight zero for the split adjoint operator on the real algebra. -/
def harrisRealLeviProjection : B →ₗ[ℝ] B :=
  zeroWeightProjector (splitAd D C)

theorem continuous_harrisRealLeviProjection : Continuous (harrisRealLeviProjection D C) :=
  IsModuleTopology.continuous_of_linearMap (harrisRealLeviProjection D C)

private def matrixEntry (i j : Fin (r + 2)) : Mat →ₗ[ℝ] ℂ where
  toFun U := U i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem harrisRealLeviProjection_witt (U : B) :
    W (harrisRealLeviProjection D C U) = leviMatrixProjection a b (W U) := by
  ext i j
  let f : B →ₗ[ℝ] ℂ := (matrixEntry i j).comp (W).toLinearMap
  let k := weight a b i - weight a b j
  have hf (Y : B) : f (splitAd D C Y) = (k : ℝ) • f Y := by
    change (W (splitAd D C Y)) i j = (k : ℝ) • (W Y) i j
    rw [splitAd_witt, lie_splitElement_apply, Complex.real_smul, Complex.ofReal_intCast]
  have h₁ := weight_le_one a b i
  have h₂ := neg_one_le_weight a b i
  have h₃ := weight_le_one a b j
  have h₄ := neg_one_le_weight a b j
  have h := zeroWeightProjector_coordinate (splitAd D C) f (k := k) (by omega) (by omega) hf U
  change (W (harrisRealLeviProjection D C U)) i j = if k = 0 then (W U) i j else 0 at h
  change (W (harrisRealLeviProjection D C U)) i j =
    if weight a b i = weight a b j then (W U) i j else 0
  simpa only [k, sub_eq_zero] using h

theorem harrisRealLeviProjection_other (U : B) (i : Places) (hi : i ≠ place) :
    e (harrisRealLeviProjection D C U) i = e U i := by
  let f : B →ₗ[ℝ] Mat :=
    ((Pi.evalAlgHom ℝ (fun _ : Places => Mat) i).comp (e).toAlgHom).toLinearMap
  have hf (Y : B) : f (splitAd D C Y) = (0 : ℝ) • f Y := by
    change e (splitAd D C Y) i = (0 : ℝ) • e Y i
    rw [splitAd_other D C Y i hi, zero_smul]
  have h := zeroWeightProjector_coordinate (splitAd D C) f (k := 0)
    (by decide) (by decide) (by simpa only [Int.cast_zero] using hf) U
  change e (harrisRealLeviProjection D C U) i = if (0 : ℤ) = 0 then e U i else 0 at h
  simpa only [ite_true] using h

theorem harrisRealLeviProjection_involution (U : B) :
    τ (harrisRealLeviProjection D C U) = harrisRealLeviProjection D C (τ U) := by
  apply zeroWeightProjector_commute (splitAd D C) (τ).linear _ U
  intro Y
  obtain ⟨c, hc⟩ := ((τ).mem_similitudeLieAlgebra_iff (X : B)).mp (X).property
  change τ (splitAd D C Y) = splitAd D C (τ Y)
  rw [splitAd_apply, splitAd_apply, (τ).apply_sub', (τ).apply_mul, (τ).apply_mul,
    (τ).apply_eq_sub_of_add_eq hc]
  simp only [mul_sub, sub_mul, Algebra.commutes c (τ Y)]
  abel

theorem harrisRealLeviProjection_one : harrisRealLeviProjection D C (1 : B) = 1 := by
  apply real_eq_of_coords D C
  · rw [harrisRealLeviProjection_witt, map_one, leviMatrixProjection_one]
  · exact harrisRealLeviProjection_other D C 1

theorem harrisRealLeviProjection_mul (U V : B)
    (hU : (W U).BlockTriangular (fun i => -weight a b i))
    (hV : (W V).BlockTriangular (fun i => -weight a b i)) :
    harrisRealLeviProjection D C (U * V) =
      harrisRealLeviProjection D C U * harrisRealLeviProjection D C V := by
  apply real_eq_of_coords D C
  · simp only [harrisRealLeviProjection_witt, map_mul]
    exact rankOneMatrixLeviProjectionStatement a b (W U) (W V) hU hV
  · intro i hi
    rw [harrisRealLeviProjection_other D C _ i hi, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply,
      harrisRealLeviProjection_other D C U i hi, harrisRealLeviProjection_other D C V i hi]

/-- Projection to weight zero commutes with the real involution and is multiplicative
on the elements whose distinguished Witt matrix is block upper triangular. -/
def HarrisRealLeviProjectionStatement : Prop :=
  (∀ U : B, τ (harrisRealLeviProjection D C U) = harrisRealLeviProjection D C (τ U)) ∧
  ∀ U V : B, (W U).BlockTriangular (fun i => -weight a b i) →
    (W V).BlockTriangular (fun i => -weight a b i) →
    harrisRealLeviProjection D C (U * V) =
      harrisRealLeviProjection D C U * harrisRealLeviProjection D C V

theorem harrisRealLeviProjectionStatement : HarrisRealLeviProjectionStatement D C :=
  ⟨harrisRealLeviProjection_involution D C, harrisRealLeviProjection_mul D C⟩

end Langlands.Shimura.KottwitzReal
