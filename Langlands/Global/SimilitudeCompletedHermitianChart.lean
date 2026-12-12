import Langlands.Global.AdelicFunctoriality.IntegralTensorGenericFiber
import Langlands.Global.SimilitudeHermitianOrderLevels
import Langlands.Global.SimilitudeNormMultiplierChart

/-! # Completed Hermitian matrix charts -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzUnramified Langlands.GroupScheme.HermitianMatrix
open scoped NumberField TensorProduct Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

local notation "Qv" v:max => FiniteCompletion ℚ v
local notation "Ov" v:max => adicCompletionIntegers ℚ v
local notation "Sv" v:max E:max => Ov v ⊗[𝓞 ℚ] (𝓞 E)
local notation "Lv" v:max E:max => (Sv v E) ⊗[Ov v] Qv v

private local instance (priority := high) (v : Global.FinitePlace ℚ) : Algebra ℚ (Qv v) :=
  instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  {v : Global.FinitePlace ℚ} {n : ℕ}

local notation "E₀" => RationalCenter B

private local instance (priority := high) : Algebra ℚ (RationalCenter B) :=
  DivisionRing.toRatAlgebra

variable (φ : PlaceCharts (RationalCenter B) B v n)

/-- Convert the local product chart into a matrix over the generic coefficient algebra. -/
def completedHermitianMatrixChart : Qv v ⊗[ℚ] B ≃+* Matrix (Fin n) (Fin n) (Lv v E₀) := by
  let e : Lv v E₀ ≃+* (∀ w : FinitePlacesAbove (RationalCenter B) v, w.1.adicCompletion E₀) :=
    IntegralTensor.genericFiberEquiv (K := ℚ) (L := E₀) v
  let eM := RingEquiv.mapMatrix (m := Fin n)
    (α := ∀ w : FinitePlacesAbove (RationalCenter B) v, w.1.adicCompletion E₀) (β := Lv v E₀) e.symm
  exact (rationalCenterChartEquiv φ).trans (Matrix.piRingEquiv.symm.trans eM)

theorem completedHermitianMatrixChart_apply (x : Qv v ⊗[ℚ] B)
    (w : FinitePlacesAbove (RationalCenter B) v) (i j : Fin n) :
    IntegralTensor.genericFiberEquiv (L := E₀) v (completedHermitianMatrixChart φ x i j) w =
      rationalCenterChartEquiv φ x w i j := by
  change IntegralTensor.genericFiberEquiv (L := E₀) v
    ((IntegralTensor.genericFiberEquiv (L := E₀) v).symm _) w = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- Determinant one in the coefficient algebra is equivalent to determinant one
in every factor of the completed product chart. -/
theorem det_completedHermitianMatrixChart_eq_one (x : Qv v ⊗[ℚ] B) :
    (completedHermitianMatrixChart φ x).det = 1 ↔
      ∀ w, (rationalCenterChartEquiv φ x w).det = 1 := by
  let e := IntegralTensor.genericFiberEquiv (L := E₀) v
  let f (w : FinitePlacesAbove (RationalCenter B) v) : Lv v E₀ →+* w.1.adicCompletion E₀ :=
    (Pi.evalRingHom (fun q : FinitePlacesAbove (RationalCenter B) v => q.1.adicCompletion E₀) w).comp
      e.toRingHom
  have h (w : FinitePlacesAbove (RationalCenter B) v) :
      f w (completedHermitianMatrixChart φ x).det = (rationalCenterChartEquiv φ x w).det := by
    rw [(f w).map_det (completedHermitianMatrixChart φ x)]
    congr 1
    exact Matrix.ext fun i j => completedHermitianMatrixChart_apply φ x w i j
  constructor
  · intro hx w
    rw [← h w, hx, _root_.map_one]
  · intro hx
    apply e.injective
    funext w
    change f w (completedHermitianMatrixChart φ x).det = f w 1
    rw [h w, hx w, _root_.map_one]

/-- The matrix order in the tensor coefficient algebra is the pullback of the
full integral matrix rings in the completed product. -/
theorem matrixOrder_completedHermitianMatrixChart :
    RingModel.matrixOrder (R := Ov v) (S := Sv v E₀) (K := Qv v) (completedHermitianMatrixChart φ) =
      (integralMatrices (RationalCenter B) v n).comap (rationalCenterChartEquiv φ).toRingHom := by
  ext x
  change (∀ i j, completedHermitianMatrixChart φ x i j ∈
    Set.range (Algebra.TensorProduct.includeLeftRingHom (R := Ov v) :
      Sv v E₀ →+* Lv v E₀)) ↔
      ∀ w i j, rationalCenterChartEquiv φ x w i j ∈ w.1.adicCompletionIntegers E₀
  simp only [IntegralTensor.mem_range_includeLeft_iff, completedHermitianMatrixChart_apply φ]
  exact ⟨fun h w i j => h i j w, fun h i j w => h w i j⟩

variable (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

theorem mem_rationalNormMultiplierMap_ker_iff_completedHermitianMatrixChart
    (g : (σ.baseChange (Qv v)).similitudes) :
    g ∈ (σ.rationalNormMultiplierMap hσ (Qv v)).ker ↔
      (σ.baseChange (Qv v)).multiplier g = 1 ∧
        (completedHermitianMatrixChart φ ((σ.baseChange (Qv v)).underlyingUnit g)).det = 1 := by
  rw [det_completedHermitianMatrixChart_eq_one φ,
    mem_rationalNormMultiplierMap_ker_iff_chart σ hσ φ]

theorem mem_rationalTwistNormMultiplierMap_ker_iff_completedHermitianMatrixChart
    (a : Bˣ) (ha : σ (a : B) = a) (g : ((σ.hermitianTwist a ha).baseChange (Qv v)).similitudes) :
    g ∈ (σ.rationalTwistNormMultiplierMap hσ (Qv v) a ha).ker ↔
      ((σ.hermitianTwist a ha).baseChange (Qv v)).multiplier g = 1 ∧
        (completedHermitianMatrixChart φ
          (((σ.hermitianTwist a ha).baseChange (Qv v)).underlyingUnit g)).det = 1 := by
  rw [det_completedHermitianMatrixChart_eq_one φ,
    mem_rationalTwistNormMultiplierMap_ker_iff_chart σ hσ φ]

end Langlands.Shimura.AlgebraInvolution
