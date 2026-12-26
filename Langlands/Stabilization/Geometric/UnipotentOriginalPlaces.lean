import Langlands.Stabilization.Geometric.LeviLocalAverage
import Langlands.Stabilization.Geometric.HeckeInterpolation
import Langlands.Stabilization.Geometric.UnipotentLocalClasses

/-! # The original unipotent level from integration over the completions -/

noncomputable section
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open MeasureTheory MeasureTheory.Measure
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact GeometricTests.partTopology
  OrbitalLift.place_locallyCompact GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}

namespace LeviInduction

/-- Local subgroups and measures chosen once for each source component. -/
structure PlaceIntegral (I : LeviInduction A) where
  R : ∀ i, I.embedding.RationalParabolic i
  K : ∀ i, (R i).LocalIwasawa A.V
  du : ∀ i, ∀ v : A.V, Measure (PlaceGroupPoints F (R i).U v.val)
  haarU : ∀ i v, (du i v).IsHaarMeasure

namespace PlaceIntegral

variable {I : LeviInduction A} (D : I.PlaceIntegral)

def integration : I.Integration := I.integrationOfPlaces D.R D.K D.du D.haarU

/-- The constant term at a point of the source height group expressed
using the individual compact and radical measures. -/
def value (i : I.M.G.Index) (h : UnipotentRadicalCellsStatement.{u})
    (f : A.T.space) (a : I.sourceAt i) : ℂ :=
  D.integration.halfModulus i h a *
    ∫ x, ∫ y, let k := ((D.K i).compactMap A.Z A.T.arch y).val
              let u := ((D.R i).radicalMap A.Z A.V A.T.arch x).val
              f.val ⟨A.G.indices A.V (I.embedding.index i),
                k⁻¹ * ((Integration.inclusion i a).val * u) * k⟩
            ∂Measure.pi (D.K i).probability ∂Measure.pi (D.du i)

theorem integration_value (i : I.M.G.Index) (h : UnipotentRadicalCellsStatement.{u})
    (f : A.T.space) (a : I.sourceAt i) : D.integration.value i h f a = D.value i h f a :=
  I.value_of_places D.R D.K D.du D.haarU i h f a

/-- Compatibility of the constant term relation with the local Haar scales.
One representative for each test and source component suffices. -/
def Realizes (h : UnipotentRadicalCellsStatement.{u}) : Prop :=
  ∀ i f, ∃ g, I.constantTerm f g ∧ ∀ a : I.sourceAt i,
    g.val ⟨I.M.G.indices I.M.V i,a⟩ = D.value i h f a

variable {D} {h : UnipotentRadicalCellsStatement.{u}}

theorem Realizes.integral (hd : D.Realizes h) (i : I.M.G.Index) (f : A.T.space) :
    ∃ g, I.constantTerm f g ∧ ∀ a : I.sourceAt i,
      g.val ⟨I.M.G.indices I.M.V i,a⟩ = D.integration.value i h f a := by
  obtain ⟨g,hg,he⟩ := hd i f
  exact ⟨g,hg,fun a => (he a).trans (D.integration_value i h f a).symm⟩

end PlaceIntegral
end LeviInduction

namespace CoefficientSystem.Resolved.RawFamilies

variable [DecidableEq (Place F)] {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    (H : X.RawFamilies) (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})

/-- Construct all measured induction rows at the original set, independently
of the choice of any new place. -/
def originalOfPlaces (M : X.HeckeRealization) (ha : A ∈ X.cases)
    (L : X.LeviData A) [PartialOrder L.L.Index] (hu : A.G.FiniteLocalUnipotent)
    (D : ∀ i, (L.L.levi i).PlaceIntegral)
    (hr : UnipotentRadicalCellsStatement.{u}) (hn : ∀ i, (D i).Realizes hr)
    (hs : UnipotentRadicalSupportStatement.{u,v,w,r,u}) (hc : ConjugacyMeasureStatement.{u})
    (ho : OrbitalMeasureExpansionStatement.{u,u,u}) (hp : ParabolicConjugacyMeasureStatement.{u}) :
    H.Original hl A :=
  let P := H.parabolics hl L (hu.representatives A.V) hr (fun i => (D i).integration)
    (fun i => (hn i).integral)
  H.original hl M ha P (fun i => M.approximatesSmooth (L.member i)) hs hc ho hp hr

end CoefficientSystem.Resolved.RawFamilies
end Langlands.Stabilization.Geometric
