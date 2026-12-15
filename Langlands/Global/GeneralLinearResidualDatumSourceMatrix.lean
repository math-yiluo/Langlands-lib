import Langlands.Global.GeneralLinearResidualIntervalLaplaceDecay
import Langlands.Global.GeneralLinearResidualDatumInitialPlane

/-! # Source Fourier coordinates on interval charts -/
noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

variable {b : ℕ} (d : Fin b → ℕ)

namespace HeightIntervalChart
variable (D : HeightIntervalChart b)

/-- Each original block has the rank of its interval. -/
def MatchesRanks : Prop := ∀ i, D.d (D.slots i).1 = d i + 1

theorem datumSingletonChart_matches (hb : 0 < b) : (datumSingletonChart d hb).MatchesRanks d :=
  fun _ => rfl

/-- Repeat the imaginary centre of each interval at its block slots. -/
def datumExpansion (hD : D.MatchesRanks d) (x : D.Centre) : DatumCentreSpace d := by
  refine ⟨fun i => x.val (D.slots i).1, ?_⟩
  rw [LinearMap.mem_ker, intervalCentreForm_apply]
  simp only [one_mul, ← show ∀ i, D.d (D.slots i).1 = d i + 1 from hD]
  rw [Equiv.sum_comp D.slots (fun p => (D.d p.1 : ℝ) * x.val p.1), Fintype.sum_sigma]
  have hx := LinearMap.mem_ker.mp x.property
  rw [intervalCentreForm_apply] at hx
  simpa [nsmul_eq_mul, mul_assoc] using hx

theorem datumExpansion_injective (hD : D.MatchesRanks d) :
    Function.Injective (D.datumExpansion d hD) := by
  intro x y hxy
  apply Subtype.ext
  funext i
  obtain ⟨j, hj⟩ := D.slots.surjective ⟨i, ⟨0, D.hm i⟩⟩
  have h := congrArg (fun z : DatumCentreSpace d => z.val j) hxy
  change x.val (D.slots j).1 = y.val (D.slots j).1 at h
  rw [hj] at h
  exact h

end HeightIntervalChart

namespace DatumGramContour
variable {F d} {a : ℕ} {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)

private theorem exists_sourceMatrix :
    ∃ T : Fin b → Fin C.m → ℝ, ∀ x : DatumCentreSpace d, ∀ j,
      ∑ i, x.val i * T i j = C.centreEquiv.symm x j := by
  obtain ⟨L, hL⟩ := (DatumCentreSpace d).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let A := C.centreEquiv.symm.toLinearMap.comp L
  refine ⟨fun i => A (Pi.single i 1), fun x j => ?_⟩
  have he : ∑ i, x.val i • Pi.single i (1 : ℝ) = x.val := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h : A x.val = C.centreEquiv.symm x := by
    change C.centreEquiv.symm (L x.val) = _
    rw [show L x.val = x from DFunLike.congr_fun hL x]
  rw [← h, ← he, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp [Pi.single_apply]

/-- An extension of the inverse real source chart to all block tuples. -/
def sourceMatrix : Fin b → Fin C.m → ℝ := C.exists_sourceMatrix.choose

theorem sourceMatrix_apply (x : DatumCentreSpace d) (j : Fin C.m) :
    ∑ i, x.val i * C.sourceMatrix i j = C.centreEquiv.symm x j :=
  C.exists_sourceMatrix.choose_spec x j

theorem sourceMatrix_parameter (u x : DatumCentreSpace d) :
    blockHeightParameter C.sourceMatrix (datumCentrePoint d u x) =
      shiftedHeightParameter (WithLp.toLp 2 (C.centreEquiv.symm u))
        (WithLp.toLp 2 (C.imaginaryEquiv.symm x)) := by
  obtain ⟨t, rfl⟩ := C.imaginaryEquiv.surjective x
  rw [LinearEquiv.symm_apply_apply]
  have he : C.centreEquiv.symm (C.imaginaryEquiv t) = (2 * Real.pi : ℝ) • t := by
    change C.centreEquiv.symm ((2 * Real.pi : ℝ) • C.centreEquiv t) = _
    rw [map_smul, LinearEquiv.symm_apply_apply]
  funext j
  have hsum (y : DatumCentreSpace d) :
      (∑ i, (y.val i : ℂ) * (C.sourceMatrix i j : ℂ)) = (C.centreEquiv.symm y j : ℂ) := by
    exact_mod_cast C.sourceMatrix_apply y j
  simp only [blockHeightParameter, datumCentrePoint, add_mul, mul_right_comm _ Complex.I,
    Finset.sum_add_distrib, ← Finset.sum_mul, hsum, he]
  rfl

theorem injective_planeFrequency (D : HeightIntervalChart b) (hD : D.MatchesRanks d) :
    Function.Injective (D.planeFrequency C.sourceMatrix) := by
  let e := intervalCentreEuclideanEquiv D.m D.d D.hm
  have hcoord (v : IntervalCentreEuclideanSpace D.m D.d) (j : Fin C.m) :
      D.planeFrequency C.sourceMatrix v j =
        C.centreEquiv.symm (D.datumExpansion d hD (e.symm v)) j / (2 * Real.pi) := by
    rw [← C.sourceMatrix_apply]
    rfl
  intro v w h
  apply e.symm.injective
  apply D.datumExpansion_injective d hD
  apply C.centreEquiv.symm.injective
  funext j
  have hj := congrArg (fun y : EuclideanSpace ℝ (Fin C.m) => y j) h
  dsimp only at hj
  rw [hcoord, hcoord] at hj
  exact (div_left_inj' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hj

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
