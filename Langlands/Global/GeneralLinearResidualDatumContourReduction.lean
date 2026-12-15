import Langlands.Global.GeneralLinearResidualDatumGramAverage
import Langlands.Global.GeneralLinearResidualDatumIntervalBound

/-! # Reduction to averaged Weyl integrals on a regular contour -/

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

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

/-- For each higher datum and test section, a regular real part where the initial
kernels are absolutely integrable and the averaged Weyl sum admits a finite
expansion on centred interval contours. -/
def HasHigherDatumContourExpansion (F : Type) [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] (a : ℕ) : Prop :=
  ∀ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
    (S : ∀ i, CuspidalOperatorRealization F (d i)), 3 ≤ b →
    (∀ i, IsTrivialOnSplitCentre (S i)) → ∀ (Q : ∀ i, CuspidalSpectralPresentation.{0,0} (S i)),
    (∀ i, HasIrreducibleAdmissibleComponents (Q i)) →
    ∀ (φ : AdelicGL F (a + 1) → ℂ), IsCuspidalDatumSection d hd S φ →
    ∀ (f : (Fin b → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart),
      ∃ u : DatumCentreSpace d, C.Regular (C.centreEquiv.symm u) ∧
        C.IntegrableInitialKernel φ f u ∧
        C.averagedPairing hc φ f u ∈ intervalGramSpan b (HasCommonDatumClass F S)

theorem HasHigherDatumContourExpansion.intervalBounds {a : ℕ}
    (h : HasHigherDatumContourExpansion F a) : HasHigherDatumIntervalBounds F a := by
  intro b d hd S hb hS Q hQ φ hφ f hf hs
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨u, hu, hint, hav⟩ := h b d hd S hb hS Q hQ φ hφ f hf hs C hc
  apply HasIntervalGramExpansion.bound
  rw [hasIntervalGramExpansion_iff]
  have hpair : (fun y z => ⟪projectedDatumPacket F a d hd hS hφ hf hs y,
      projectedDatumPacket F a d hd hS hφ hf hs z⟫_ℂ) =
      (c : ℂ) • C.averagedPairing hc φ f u := by
    rw [← C.initialPairing_eq_averagedPairing hc hint]
    exact funext fun y => funext fun z => he u hu hf hs y z
  rw [hpair]
  exact Submodule.smul_mem _ _ hav

theorem residualSpehDatum_of_averagedPairings
    (hc : ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)],
      HasEqualPairContinuation F)
    (hg : ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (a : ℕ),
      HasHigherDatumContourExpansion F a) : GeneralLinearResidualSpehDatumStatement :=
  residualSpehDatum_of_datumIntervalBounds hc fun K _ _ _ a => (hg K a).intervalBounds K

end Langlands.Global.GeneralLinearResidual
