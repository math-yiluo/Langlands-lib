import Langlands.Stabilization.Geometric.LeviPlaceModulus
import Langlands.Stabilization.Geometric.StronglyRegularRadical
import Langlands.Stabilization.Geometric.RadicalDisplacement

/-! # Radical displacement at a strongly regular Levi image over a completion -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open Langlands.QuotientIntegration
open scoped Classical CategoryTheory.MonObj NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift GlobalLeviEmbedding.RationalParabolic
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_locallyCompact place_secondCountable partTopology affine_radical finiteType_radical

/-- At a strongly regular ambient image the displacement on the actual
radical over the completion is bijective and has a unique Haar volume factor. -/
def LeviPlaceDisplacementStatement : Prop :=
  RationalRadicalConjugationStatement.{u} → StronglyRegularRadicalStatement.{u} →
  RadicalDisplacementStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {m : GlobalLeviEmbedding M G} {i : M.Index} (R : m.RationalParabolic i)
    (s : Place F) (x : ((M.localGroup s).component ((M.localization s).index i)).points)
    (α : PlaceGroupPoints F R.U s ≃ₜ* PlaceGroupPoints F R.U s),
    let y := rationalPoints.map (m.atComponent i s) x
    ((G.localGroup s).component ((G.localization s).index (m.index i))).StronglyRegular y →
    (∀ u, R.placeRadical s (α u) = y⁻¹ * R.placeRadical s u * y) →
    Function.Bijective (twistedConjugationMap α) ∧ ∃! J, DisplacementVolume α J

end Langlands.Stabilization.Geometric
