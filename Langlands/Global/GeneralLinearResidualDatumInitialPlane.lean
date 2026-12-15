import Langlands.Global.GeneralLinearResidualIntervalGramPlane
import Langlands.Global.GeneralLinearResidualDatumInitialIntegrability
import Langlands.Global.GeneralLinearResidualDatumContourReduction

/-! # From averaged kernels to singleton interval planes -/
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

/-- One interval of length one for each block, in the order of the datum. -/
def datumSingletonChart (hb : 0 < b) : HeightIntervalChart b where
  k := b
  hk := hb
  m := fun _ => 1
  d := fun i => d i + 1
  hm := fun _ => Nat.zero_lt_one
  hd := fun _ => Nat.succ_pos _
  slots := {
    toFun := fun i => ⟨i, 0⟩
    invFun := Sigma.fst
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨i, j⟩; exact congrArg (Sigma.mk i) (Subsingleton.elim _ _) }

/-- Euclidean coordinates for the imaginary part of an initial contour. -/
def datumSingletonEquiv := intervalCentreEuclideanEquiv (fun _ : Fin b => 1)
  (fun i => d i + 1) (fun _ => Nat.zero_lt_one)

theorem datumSingletonChart_parameter (hb : 0 < b) (u x : DatumCentreSpace d) :
    (datumSingletonChart d hb).planeParameter u (datumSingletonEquiv d x) = datumCentrePoint d u x := by
  funext i
  simp [HeightIntervalChart.planeParameter, datumSingletonChart, datumSingletonEquiv,
    intervalArray, intervalExponent, datumCentrePoint]

namespace DatumGramContour
variable {F d} {a : ℕ} {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)

/-- The compactly averaged coefficient in Euclidean coordinates. -/
def initialPlaneKernel (φ : AdelicGL F (a + 1) → ℂ) (f : (Fin b → ℝ) → ℂ)
    (u : DatumCentreSpace d) (i : Fin C.l) :=
  C.averagedKernel φ f u i ∘ (datumSingletonEquiv d).symm

theorem exists_initialPlane_scale (hb : 0 < b) (hc : C.HasCorootChart) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ {φ : AdelicGL F (a + 1) → ℂ} {f : (Fin b → ℝ) → ℂ}
      {u : DatumCentreSpace d}, C.IntegrableInitialKernel φ f u →
      (∀ i, Integrable (C.initialPlaneKernel φ f u i)) ∧
      C.averagedPairing hc φ f u = (c : ℂ) • ∑ i,
        (datumSingletonChart d hb).planeEntry u (C.weylOrder hc i) (C.initialPlaneKernel φ f u i) := by
  obtain ⟨c, hc', he⟩ := (datumSingletonChart d hb).exists_centreEntry_scale
  refine ⟨c, hc', fun {φ f u} hint => ⟨fun i => (he u (C.weylOrder hc i)
    (C.averagedKernel φ f u i)).1 (C.integrable_averagedKernel hint i), ?_⟩⟩
  rw [Finset.smul_sum]
  funext y z
  simp only [averagedPairing, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrFun (congrFun (he u (C.weylOrder hc i) (C.averagedKernel φ f u i)).2 y) z
  simp only [← datumSingletonChart_parameter d hb]
  exact hi

end DatumGramContour

variable [CompactSpace (AdeleQuotient F)]

/-- It suffices to deform the finite sum on some sufficiently regular plane,
with absolute integrability of its Euclidean coefficients available. -/
theorem HasHigherDatumContourExpansion.of_initialPlanes {a : ℕ}
    (h : ∀ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
      (S : ∀ i, CuspidalOperatorRealization F (d i)) (hb : 3 ≤ b),
      (∀ i, IsTrivialOnSplitCentre (S i)) → ∀ (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i)),
      (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
      ∀ (φ : AdelicGL F (a + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
      ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (R : ℝ),
        ∃ u : DatumCentreSpace d, C.RegularAt R (C.centreEquiv.symm u) ∧
          ((∀ i, Integrable (C.initialPlaneKernel φ f u i)) →
          (∑ i, (datumSingletonChart d (by omega)).planeEntry u (C.weylOrder hc i)
            (C.initialPlaneKernel φ f u i)) ∈ intervalGramSpan b (HasCommonDatumClass F S))) :
    HasHigherDatumContourExpansion F a := by
  intro b d hd S hb hS Q hQ φ hφ f hf hs C hc
  obtain ⟨R, hR⟩ := C.exists_integrableInitialKernel hS hφ
  obtain ⟨u, hu, hm⟩ := h b d hd S hb hS Q hQ φ hφ f hf hs C hc R
  obtain ⟨hreg, hi⟩ := hR u hu
  have hint := hi hf hs
  obtain ⟨c, _, he⟩ := C.exists_initialPlane_scale (by omega) hc
  obtain ⟨h₁, h₂⟩ := he hint
  refine ⟨u, hreg, hint, ?_⟩
  rw [h₂]
  exact Submodule.smul_mem _ _ (hm h₁)

end Langlands.Global.GeneralLinearResidual
