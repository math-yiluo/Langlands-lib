import Langlands.Endoscopy.GlobalPacket.Exhaustion.SymmetricAlgebra
import Langlands.Endoscopy.GlobalPacket.Exhaustion.AllowedLevels

/-! # Positive allowed tests at cofinal finite levels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
open Langlands.Stabilization Langlands.Stabilization.Global Langlands.Stabilization.Spectral
open Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

/-- The level, approximation and positivity inputs for detecting the whole
ordinary discrete space are available simultaneously. -/
def PositiveTestsStatement : Prop :=
  PlaceTestsStatement → FiniteSlicesStatement → StandardModel.FinitePlaceProductStatement →
  HeckeLevelsStatement → RestrictedHeckeStatement → AllowedLevelsStatement →
  HeckeKernelsStatement → SymmetricKernelsStatement → AdelicHeckeTestStatement →
  SymmetricAlgebraStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    (σ : HeckeData.Symmetries F X.G), HeckeData.Covers X.U.K → LocalInvolutions X.D σ X.U.K →
    ∃ (J : Type) (V : J → Finset (FinitePlace F)) (hV : ∀ j, X.V ⊆ V j)
      (f : ∀ j, X.Level (V j)),
      (∀ j, AllowedTest (D.level (V j) (hV j)).twist.smooth X.D σ X.U.K (V j) (f j).val) ∧
      ApproximatesLocalKernels Measure.haar V (fun j => (f j).val) ∧
      (∀ j, ∃ T : Lp ℂ 2 (canonicalMeasure F X.G) →L[ℂ] Lp ℂ 2 (canonicalMeasure F X.G),
        canonicalIntegratedAction F X.G D.reductive (f j).val (D.test (includeLevel (f j))) =
          star T * T)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
