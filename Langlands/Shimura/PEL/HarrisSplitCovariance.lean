import Langlands.Shimura.PEL.HarrisRealSplitParameter
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Evaluation covariance along the Harris split subgroup -/

noncomputable section

open Algebra NumberField
open Langlands.Algebra.RankOneMatrix (splitElement)
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)
  {V M W : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup W] [NormedSpace ℂ W]

local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "X" => harrisRealSplitGenerator D C
local notation "H" => splitElement (0 : Fin (r + 2)) (Fin.last (r + 1))

/-- Differentiable split orbits with an exponential evaluation covariance give
an evaluation eigenvalue for the actual Witt split Lie direction. -/
def HarrisSplitCovarianceStatement (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (act : G → M → M) (j : V →ₗ[ℂ] M) (ev : M →L[ℂ] W) (h s : ℂ) : Prop :=
  (∀ v, HasDerivAt (fun t : ℝ => act (D.pointsExp C (t • X)) (j v))
    (j (π ((1 : ℂ) ⊗ₜ[ℝ] X) v)) 0) →
  (∀ (v : V) (t : ℝ), ev (act (D.pointsExp C (t • X)) (j v)) =
    (Complex.exp (h * (t : ℂ)) *
      (harrisRealRankOneTwist D C (Nat.succ_pos r) s (harrisRealSplitPoint D C t) : ℂ)) •
      ev (j v)) →
  (ev.toLinearMap.comp j).comp (π (D.harrisActualWittLie C H)) =
    (h + s) • (ev.toLinearMap.comp j)

theorem harrisSplitCovariance (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (act : G → M → M) (j : V →ₗ[ℂ] M) (ev : M →L[ℂ] W) (h s : ℂ) :
    HarrisSplitCovarianceStatement D C π act j ev h s := by
  intro hderiv hcov
  apply LinearMap.ext
  intro v
  change ev (j (π (D.harrisActualWittLie C H) v)) = (h + s) • ev (j v)
  rw [← harrisRealSplitGenerator_complex D C]
  have heval := (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hderiv v)
  change HasDerivAt (fun t : ℝ => ev (act (D.pointsExp C (t • X)) (j v)))
    (ev (j (π ((1 : ℂ) ⊗ₜ[ℝ] X) v))) 0 at heval
  have hcurve : (fun t : ℝ => ev (act (D.pointsExp C (t • X)) (j v))) =
      fun t : ℝ => Complex.exp ((t : ℂ) * (h + s)) • ev (j v) := by
    funext t
    rw [hcov v t, harrisRealSplitPoint_twist D C, ← Complex.exp_add]
    rw [mul_add, mul_comm (t : ℂ) h, mul_comm (t : ℂ) s]
  rw [hcurve] at heval
  have hscalar : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (h + s))) (h + s) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (h + s)).cexp
  exact heval.unique (hscalar.smul_const (ev (j v)))

end Langlands.Shimura.KottwitzReal
