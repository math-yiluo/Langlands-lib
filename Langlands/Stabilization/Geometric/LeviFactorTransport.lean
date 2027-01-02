import Langlands.Stabilization.Geometric.LeviPlaceFactors
import Langlands.Stabilization.Geometric.RadicalDisplacementPair

/-! # Ordinary invariance of the normalized local factor -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.HaarModulus
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj NNReal ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction LeviInduction.Integration OrbitalLift
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_locallyCompact place_secondCountable partTopology pointSigma pointSigma_borel
  GlobalLeviEmbedding.RationalParabolic.affine_radical
  GlobalLeviEmbedding.RationalParabolic.finiteType_radical

/-- With the global component fixed, the normalized factor only depends
on the ordinary orbit modulo the local central torus. -/
def LeviFactorTransportStatement : Prop :=
  LeviPlaceIwasawaStatement.{u} → RadicalDisplacementPairStatement.{u,u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.PlaceIntegral) (P : HaarFamily I.M.Z I.M.V) (Q : HaarFamily A.Z A.V)
    (i : I.M.G.Index) (s : A.V)
    (x g : ((I.M.G.localGroup s.val).component ((I.M.G.localization s.val).index i)).points)
    (z : I.M.Z.LocalPoints s.val) (t : ℝ≥0),
    let m := (I.M.G.localization s.val).index i
    D.NormalizedFactor P Q i s
      (rationalPoints.map ((I.M.Z.localTorus s.val).embed m) z * MulAut.conj g x) t ↔
      D.NormalizedFactor P Q i s x t

end Langlands.Stabilization.Geometric
