import Langlands.Stabilization.Geometric.HaarOrbitProduct
import Langlands.Stabilization.Geometric.ParabolicMeasureProduct
import Langlands.Stabilization.Geometric.LeviVolumeProfile
import Langlands.Stabilization.Geometric.UnipotentOriginalPlaces

/-! # Induced volumes from the places of a regular orbit -/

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
    {I : LeviInduction A} (D : I.PlaceIntegral) (i : I.M.G.Index) (s : A.V)

/-- The Levi, radical and compact maps at one place, in the component
of the target indexed by the global Levi embedding. -/
def localOrbit (z : (((I.M.G.localGroup s.val).component ((I.M.G.localization s.val).index i)).points ×
    PlaceGroupPoints F (D.R i).U s.val) × (D.K i).K s) :
    ((A.G.localGroup s.val).component ((A.G.localization s.val).index (I.embedding.index i))).points :=
  let e := ((A.G.localization s.val).component (I.embedding.index i)).fromPlacePoints
  let a := rationalPoints.map (I.embedding.atComponent i s.val) z.1.1
  let b := e ((D.R i).U.affinePointsTarget ((D.R i).j ≫ (D.R i).p) (placeCompletion F s.val) z.1.2)
  let k := e z.2.val
  k⁻¹ * (a * b) * k

/-- Local parabolic image of a measure on the Levi component, using the
radical Haar measure of the constant term and compact probability Haar. -/
def localMeasure (l : Measure ((I.M.G.localGroup s.val).component
    ((I.M.G.localization s.val).index i)).points) :=
  ((l.prod (D.du i s)).prod ((D.K i).probability s)).map (D.localOrbit i s)

end LeviInduction.PlaceIntegral

/-- Comparison on regular lifts with the specified Weil normalizations.
The local ratios have product equal to the global ratio before the
square root of the action modulus is applied. -/
def LeviPlaceVolumeStatement : Prop :=
  HaarOrbitProductStatement.{u} → ParabolicMeasureProductStatement.{u} →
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
    ∀ (l : ∀ s : I.M.V, QuotientMeasure (x.val s))
      (k : ∀ s : A.V, QuotientMeasure ((inclusion i x).val.val s)),
      (∀ s, P.LocalAt s ((I.M.G.localization s.val).index i) (l s)) →
      (∀ s, Q.LocalAt s ((A.G.localization s.val).index (I.embedding.index i)) (k s)) →
      let ω := fun s : A.V => D.localMeasure i s (l ⟨s.val,I.places.symm ▸ s.property⟩).image
      let ρ := parabolicMeasure (m.onLevi (inclusion i)) (D.integration.du i) (D.integration.dk i)
      let T := D.integration.factors i h
      let Δ := restrictCharacter T.U T.M T.decomp.levi_le_normalizer
      (∀ t : ∀ s : A.V, Set ((A.G.localGroup s.val).component
          ((A.G.localization s.val).index (I.embedding.index i))).points,
        (∀ s, MeasurableSet (t s)) → ρ (Subtype.val ⁻¹' Set.pi Set.univ t) = ∏ s, ω s (t s)) ∧
      ∀ q : ℝ≥0, D.integration.InducedVolume h i x m n q ↔
        ∃! c : A.V → ℝ≥0, q = NNReal.sqrt (Δ (inclusion i x) : ℝ≥0) * ∏ s, c s ∧
          ∀ s, c s ≠ 0 ∧ ω s = (c s : ℝ≥0∞) • (k s).image

end Langlands.Stabilization.Geometric
