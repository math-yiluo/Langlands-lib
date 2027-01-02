import Langlands.Stabilization.Geometric.LeviFactorTransport
import Langlands.Stabilization.Geometric.LeviSampleProfile

/-! # Ordinary projections and normalized factors -/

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

open RegularOrbit
attribute [local instance] GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel ParabolicFactors.compactU

namespace LeviInduction.PlaceIntegral
variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.PlaceIntegral) (P : HaarFamily I.M.Z I.M.V) (Q : HaarFamily A.Z A.V)

/-- A factor at a point of the local multiple group, with the global
source component still specified. -/
def FactorAt (i : I.M.G.Index) (s : A.V)
    (p : (I.M.G.localGroup s.val).toMultipleGroup.points) (t : ℝ≥0) : Prop :=
  ∃ x, p = ⟨(I.M.G.localization s.val).index i,x⟩ ∧ D.NormalizedFactor P Q i s x t

/-- Compare the choices on different global components only at identical
points of their local images. -/
def AgreesAt (s : A.V) : Prop :=
  ∀ (i j : I.M.G.Index)
    (x : ((I.M.G.localGroup s.val).component ((I.M.G.localization s.val).index i)).points)
    (y : ((I.M.G.localGroup s.val).component ((I.M.G.localization s.val).index j)).points),
    (⟨(I.M.G.localization s.val).index i,x⟩ : (I.M.G.localGroup s.val).toMultipleGroup.points) =
      ⟨(I.M.G.localization s.val).index j,y⟩ →
    ∀ t, D.NormalizedFactor P Q i s x t ↔ D.NormalizedFactor P Q j s y t

end LeviInduction.PlaceIntegral

/-- Each ordinary projection recovers the local sample once the global
component is fixed. Agreement over identical local points removes the
component choice and implies dependence only on the ordinary projection. -/
def LeviFactorProjectionStatement : Prop :=
  LeviPlaceIwasawaStatement.{u} → RationalRadicalConjugationStatement.{u} →
  StronglyRegularRadicalStatement.{u} → RadicalDisplacementStatement.{u} →
  LeviPlaceDisplacementStatement.{u} → LeviRegularConjugacyStatement.{u} →
  LeviPlaceCentralizerStatement.{u} → OrbitalIwasawaStatement.{u} →
  ParabolicDisplacementStatement.{u} → LeviPlaceFactorsStatement.{u,v,w,r} →
  RadicalDisplacementPairStatement.{u,u} → LeviFactorTransportStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.PlaceIntegral) (P : HaarFamily I.M.Z I.M.V) (Q : HaarFamily A.Z A.V),
    (∀ s : A.V, Function.Injective (I.M.G.localization s.val).index → D.AgreesAt P Q s) ∧
    ∀ (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V) α β t,
      D.SampleProfile P Q δ ε α β t →
      (∀ b : ↥δ.orbits, ∃ i, ∀ s : A.V,
        let w : I.M.V := ⟨s.val,I.places.symm ▸ s.property⟩
        ∀ p ∈ (project δ b w).val, ∀ u, D.FactorAt P Q i s p u ↔ u = t b s) ∧
      ∀ s : A.V, D.AgreesAt P Q s →
        let w : I.M.V := ⟨s.val,I.places.symm ▸ s.property⟩
        (∀ b : ↥δ.orbits, ∀ p ∈ (project δ b w).val, ∀ u,
          (∃ i, D.FactorAt P Q i s p u) ↔ u = t b s) ∧
        ∀ b c : ↥δ.orbits, project δ b w = project δ c w → t b s = t c s

end Langlands.Stabilization.Geometric
