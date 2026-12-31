import Langlands.Stabilization.Geometric.RegularHaarAssembly
import Langlands.Stabilization.Geometric.UnipotentParabolicMeasure

/-! # Recognizing the Weil normalization on regular orbital images -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open scoped Classical CategoryTheory.MonObj ENNReal

universe u
namespace Langlands.Stabilization.Geometric
open OrbitalLift GeometricTests Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group LeviInduction.domainMeasurable
  pointSigma pointSigma_borel

/-- A regular orbital image on the full component product is the product
of the local images exactly for the compatible Weil normalization. It
suffices to test the masses of measurable rectangles. -/
def HaarOrbitProductStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} (P : HaarFamily W V),
    (∀ w : InfinitePlace F, Sum.inl w ∈ V) →
    ∀ {j : M.Indices V} {x : W.domain V j},
    (∀ v : V, ((M.localGroup v.val).component (j v)).StronglyRegular (x.val v)) →
    ∀ (m : QuotientMeasure x) (n : ∀ v : V, QuotientMeasure (x.val v)),
      (∀ v, P.LocalAt v (j v) (n v)) →
      (∀ v, IsFiniteMeasureOnCompacts (n v).image ∧
        ∃ s, MeasurableSet s ∧ 0 < (n v).image s ∧ (n v).image s < ∞) ∧
      (P.At m ↔ m.image.map Subtype.val = Measure.pi fun v => (n v).image) ∧
      (P.At m ↔ ∀ s : ∀ v : V, Set ((M.localGroup v.val).component (j v)).points,
        (∀ v, MeasurableSet (s v)) →
        m.image (Subtype.val ⁻¹' Set.pi Set.univ s) = ∏ v, (n v).image (s v))

end Langlands.Stabilization.Geometric
