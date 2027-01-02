import Langlands.Stabilization.Geometric.LeviRegularConjugacy
import Langlands.Stabilization.Geometric.RegularPlaceTransport

/-! # Centralizer comparison at a regular localized Levi image -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj NNReal ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_locallyCompact place_secondCountable partTopology pointSigma pointSigma_borel

/-- At a strongly regular ambient image, the induced map of full
centralizers carries the source Haar measure to a unique positive
multiple of the target Haar measure, recorded in the ambient space. -/
def LeviPlaceCentralizerStatement : Prop :=
  LeviRegularConjugacyStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    (m : GlobalLeviEmbedding M G) (i : M.Index) (s : Place F)
    (x : ((M.localGroup s).component ((M.localization s).index i)).points),
    let j := rationalPoints.map (m.atComponent i s)
    ((G.localGroup s).component ((G.localization s).index (m.index i))).StronglyRegular (j x) →
    ∀ (l : QuotientMeasure x) (k : QuotientMeasure (j x))
      (dm σ : Measure ((M.localGroup s).component ((M.localization s).index i)).points)
      (dg τ : Measure ((G.localGroup s).component ((G.localization s).index (m.index i))).points),
      WithImage l dm σ → WithImage k dg τ →
      ∃! b : ℝ≥0, 0 < b ∧ σ.map j = (b : ℝ≥0∞) • τ

end Langlands.Stabilization.Geometric
