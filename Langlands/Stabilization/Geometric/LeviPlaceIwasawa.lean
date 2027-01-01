import Langlands.Stabilization.Geometric.LeviPlaceModulus
import Langlands.Stabilization.Geometric.OrbitalWeilTransport

/-! # Ambient Haar comparison and radical action at a single place -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj NNReal ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift GlobalLeviEmbedding.RationalParabolic
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_locallyCompact place_secondCountable partTopology pointSigma pointSigma_borel
  affine_radical finiteType_radical

namespace GlobalLeviEmbedding.RationalParabolic.LocalIwasawa
variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {m : GlobalLeviEmbedding M G} {i : M.Index} {R : m.RationalParabolic i}
    {V : Finset (Place F)} (D : R.LocalIwasawa V) (s : V)

/-- Compare the product of the three fixed local measures with the
ambient Haar measure on the localized component. -/
def Scale
    (dm : Measure ((M.localGroup s.val).component ((M.localization s.val).index i)).points)
    (du : Measure (PlaceGroupPoints F R.U s.val))
    (dg : Measure ((G.localGroup s.val).component ((G.localization s.val).index (m.index i))).points)
    (a : ℝ≥0) : Prop :=
  0 < a ∧ (dm.prod (du.prod (D.probability s))).map (fun z =>
    rationalPoints.map (m.atComponent i s.val) z.1 * (R.placeRadical s.val z.2.1 *
      ((G.localization s.val).component (m.index i)).fromPlacePoints z.2.2.val)) = (a : ℝ≥0∞) • dg

end GlobalLeviEmbedding.RationalParabolic.LocalIwasawa

/-- In the specified Iwasawa coordinates the three local Haar measures
determine a unique positive scale. The full localized Levi acts by
continuous automorphisms of the original radical over the completion. -/
def LeviPlaceIwasawaStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {m : GlobalLeviEmbedding M G} {i : M.Index} {R : m.RationalParabolic i}
    {V : Finset (Place F)} (D : R.LocalIwasawa V) (s : V),
    (∀ (dm : Measure ((M.localGroup s.val).component ((M.localization s.val).index i)).points)
      [dm.IsHaarMeasure] (du : Measure (PlaceGroupPoints F R.U s.val)) [du.IsHaarMeasure]
      (dg : Measure ((G.localGroup s.val).component ((G.localization s.val).index (m.index i))).points)
      [dg.IsHaarMeasure], ∃! a, D.Scale s dm du dg a) ∧
    ∀ x : ((M.localGroup s.val).component ((M.localization s.val).index i)).points,
      ∃! β : PlaceGroupPoints F R.U s.val ≃ₜ* PlaceGroupPoints F R.U s.val,
        ∀ u, R.placeRadical s.val (β u) = (rationalPoints.map (m.atComponent i s.val) x)⁻¹ *
          R.placeRadical s.val u * rationalPoints.map (m.atComponent i s.val) x

end Langlands.Stabilization.Geometric
