import Langlands.Stabilization.Geometric.LeviPlaceVolume
import Langlands.Stabilization.Geometric.LeviPlaceModulus

/-! # Normalized local volume from one test set -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.HaarModulus
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj NNReal ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction LeviInduction.Integration OrbitalLift
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_locallyCompact place_secondCountable partTopology pointSigma pointSigma_borel
  GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel ParabolicFactors.compactU
  GlobalLeviEmbedding.RationalParabolic.affine_radical
  GlobalLeviEmbedding.RationalParabolic.finiteType_radical

namespace LeviInduction.PlaceIntegral
variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.PlaceIntegral) (P : HaarFamily I.M.Z I.M.V) (Q : HaarFamily A.Z A.V)
    (i : I.M.G.Index)

/-- Determine a local factor by testing the parabolic image on just one
measurable set of positive finite orbital mass. -/
def Sample (s : A.V)
    (x : ((I.M.G.localGroup s.val).component ((I.M.G.localization s.val).index i)).points)
    (y : ((A.G.localGroup s.val).component ((A.G.localization s.val).index (I.embedding.index i))).points)
    (t : ℝ≥0) : Prop :=
  ∃ (l : QuotientMeasure x) (k : QuotientMeasure y)
    (a : PlaceGroupPoints F (D.R i).U s.val ≃ₜ* PlaceGroupPoints F (D.R i).U s.val) (c : ℝ≥0),
    P.LocalAt ⟨s.val,I.places.symm ▸ s.property⟩ ((I.M.G.localization s.val).index i) l ∧
    Q.LocalAt s ((A.G.localization s.val).index (I.embedding.index i)) k ∧
    (∀ u, (D.R i).placeRadical s.val (a u) = MulAut.conj y ((D.R i).placeRadical s.val u)) ∧
    t = NNReal.sqrt (mulEquivHaarChar a) * c ∧
    ∃ E, MeasurableSet E ∧ 0 < k.image E ∧ k.image E < ∞ ∧
      D.localMeasure i s l.image E = (c : ℝ≥0∞) * k.image E

/-- The samples at a lift and its image, indexed by the target places. -/
def Samples (x : I.sourceAt i) (f : A.V → ℝ≥0) : Prop :=
  ∀ s, D.Sample P Q i s (x.val ⟨s.val,I.places.symm ▸ s.property⟩) ((inclusion i x).val.val s) (f s)

end LeviInduction.PlaceIntegral

/-- On a regular lift with normalized measures and an induced volume, the
local samples are uniquely determined, positive and have that volume as
product. -/
def LeviPlaceSampleStatement : Prop :=
  HaarOrbitProductStatement.{u} → ParabolicMeasureProductStatement.{u} →
  LeviPlaceVolumeStatement.{u,v,w,r} → LeviRadicalScalesStatement.{u,v,w,r} →
  LeviPlaceModulusStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.PlaceIntegral) (h : UnipotentRadicalCellsStatement.{u})
    (P : HaarFamily I.M.Z I.M.V) (Q : HaarFamily A.Z A.V)
    (i : I.M.G.Index) (x : I.sourceAt i) (m : QuotientMeasure x)
    (n : QuotientMeasure (inclusion i x).val),
    (∀ s : I.M.V, ((I.M.G.localGroup s.val).component ((I.M.G.localization s.val).index i)).StronglyRegular
      (x.val s)) →
    (∀ s : A.V, ((A.G.localGroup s.val).component ((A.G.localization s.val).index
      (I.embedding.index i))).StronglyRegular ((inclusion i x).val.val s)) →
    P.At m → Q.At n →
    ∀ q, D.integration.InducedVolume h i x m n q →
      (∃! f, D.Samples P Q i x f) ∧
      ∀ f, D.Samples P Q i x f → (∀ s, 0 < f s) ∧ q = ∏ s, f s

end Langlands.Stabilization.Geometric
