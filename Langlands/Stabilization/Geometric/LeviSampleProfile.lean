import Langlands.Stabilization.Geometric.LeviPlaceSample
import Langlands.Stabilization.Geometric.RegularHaarNormalization

/-! # Local volume profiles on regular stable classes -/

noncomputable section
open Langlands.Global Langlands.HaarModulus
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction LeviInduction.Integration OrbitalLift RegularOrbit
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel
  ParabolicFactors.compactU

/-- Use Weil-normalized lifts of the paired orbital ratios. At each lift
record one local volume sample at each place. -/
def LeviInduction.PlaceIntegral.SampleProfile {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} {I : LeviInduction A} (D : I.PlaceIntegral)
    (P : HaarFamily I.M.Z I.M.V) (Q : HaarFamily A.Z A.V)
    (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V)
    (α β : ℂˣ) (f : ↥δ.orbits → A.V → ℝ≥0) : Prop :=
  ∀ b : ↥δ.orbits, ∃ (d : ↥ε.orbits) (i : I.M.G.Index) (x : I.sourceAt i)
      (m : QuotientMeasure x) (n : QuotientMeasure (inclusion i x).val),
    I.PairedRatios b.val d.val i x m n α β ∧ P.At m ∧ Q.At n ∧ D.Samples P Q i x (f b)

/-- Under the two basis compatibilities there exist local sample profiles.
For every such profile the row products give a volume profile. -/
def LeviSampleProfileStatement : Prop :=
  LeviStableImageStatement.{u} → LeviRegularConjugacyStatement.{u} →
  LeviOrbitSeparationStatement.{u} → LeviCosetDescentStatement.{u} →
  LeviGaloisCosetStatement.{u} → FrameInnerChangeStatement.{u} →
  LeviIndexCoverageStatement.{u} → LeviFrameCoverageStatement.{u} →
  LeviOrbitFactorsStatement.{u} → LeviOrbitCoverageStatement.{u} →
  LeviAlignedMeasuresStatement.{u,v,w,r} →
  RationalRadicalConjugationStatement.{u} → StronglyRegularRadicalStatement.{u} →
  LeviRegularMatchStatement.{u,v,w,r} → ConjugacyMeasureStatement.{u} →
  ParabolicConjugacyMeasureStatement.{u} → ParabolicSingleOrbitStatement.{u} →
  LeviVolumeProfileStatement.{u,v,w,r} →
  HaarOrbitProductStatement.{u} → ParabolicMeasureProductStatement.{u} →
  LeviPlaceVolumeStatement.{u,v,w,r} → LeviRadicalScalesStatement.{u,v,w,r} →
  LeviPlaceModulusStatement.{u,v,w,r} → LeviPlaceSampleStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.PlaceIntegral) (h : UnipotentRadicalCellsStatement.{u})
    (P : HaarFamily I.M.Z I.M.V) (Q : HaarFamily A.Z A.V),
    P.MatchesBasis I.M.D → Q.MatchesBasis A.D →
    I.M.D.RegularNormalization → A.D.RegularNormalization →
    ∀ (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V),
    I.MeetsAmbient δ ε →
    (∃ α β f, D.SampleProfile P Q δ ε α β f) ∧
    ∀ α β f, D.SampleProfile P Q δ ε α β f →
      (∀ b s, 0 < f b s) ∧ D.integration.VolumeProfile h δ ε α β (fun b => ∏ s, f b s)

end Langlands.Stabilization.Geometric
