import Langlands.Stabilization.Geometric.LeviSampleProfile
import Langlands.Stabilization.Geometric.LeviMeasureComparison

/-! # Stable comparison by separate local tests -/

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

/-- A stable comparison is detected by products of the local samples.
When a column depends only on the corresponding ordinary projection for
each place, it is equivalent to constancy in every column separately. -/
def LeviSampleComparisonStatement : Prop :=
  LeviStableImageStatement.{u} → LeviRegularConjugacyStatement.{u} →
  LeviOrbitSeparationStatement.{u} → LeviCosetDescentStatement.{u} →
  LeviGaloisCosetStatement.{u} → FrameInnerChangeStatement.{u} →
  LeviIndexCoverageStatement.{u} → LeviFrameCoverageStatement.{u} →
  LeviOrbitFactorsStatement.{u} → LeviOrbitCoverageStatement.{u} →
  LeviAlignedMeasuresStatement.{u,v,w,r} →
  RationalRadicalConjugationStatement.{u} → StronglyRegularRadicalStatement.{u} →
  LeviRegularMatchStatement.{u,v,w,r} → ConjugacyMeasureStatement.{u} →
  ParabolicConjugacyMeasureStatement.{u} → ParabolicSingleOrbitStatement.{u} →
  LeviVolumeProfileStatement.{u,v,w,r} → LeviOrbitalScaleStatement.{u,v,w,r} →
  LeviStableFibresStatement.{u,v,w,r} → LeviRegularComparisonStatement.{u,v,w,r} →
  LeviMeasureComparisonStatement.{u,v,w,r} →
  HaarOrbitProductStatement.{u} → ParabolicMeasureProductStatement.{u} →
  LeviPlaceVolumeStatement.{u,v,w,r} → LeviRadicalScalesStatement.{u,v,w,r} →
  LeviPlaceModulusStatement.{u,v,w,r} → LeviPlaceSampleStatement.{u,v,w,r} →
  LeviSampleProfileStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.PlaceIntegral) (h : UnipotentRadicalCellsStatement.{u})
    (P : HaarFamily I.M.Z I.M.V) (Q : HaarFamily A.Z A.V),
    P.MatchesBasis I.M.D → Q.MatchesBasis A.D →
    ∀ C : A.T.space →ₗ[ℂ] I.M.T.space, D.integration.RepresentsOn h Set.univ C →
    I.AdjointIdentity C → I.M.T.ApproximatesSmooth →
    (∀ f : I.M.T.space, SmoothOnDomain I.M.Z I.M.V f.val ∧ CompactSupportMod I.M.Z I.M.V f.val) →
    I.M.D.RegularNormalization → A.D.RegularNormalization →
    (∀ (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V),
      I.MeetsAmbient δ ε →
      (∃ α β t, D.SampleProfile P Q δ ε α β t) ∧
      ∀ α β t, D.SampleProfile P Q δ ε α β t →
        let compares := fun l : ℂ => ∀ f g, I.constantTerm f g →
          I.M.D.regularStableSum δ g = l * A.D.regularStableSum ε f
        (∀ l : ℂ, compares l ↔ ∀ b, (α : ℂ) * l = (((∏ s, t b s) : ℝ≥0) : ℝ) * (β : ℂ)) ∧
        ((∃ l, compares l) ↔ ∀ b c, (∏ s, t b s) = ∏ s, t c s) ∧
        ((∀ (s : A.V) (b c : ↥δ.orbits),
          let w : I.M.V := ⟨s.val,I.places.symm ▸ s.property⟩
          project δ b w = project δ c w → t b s = t c s) →
          ((∃ l, compares l) ↔ ∀ s b c, t b s = t c s))) ∧
    ∀ R : Set (I.M.ζ.RegularStableClass I.M.V),
      (∀ g, (∀ δ ∈ R, I.M.D.regularStableSum δ g = 0) → g ∈ I.M.D.stablyNull) →
      (∀ δ ∈ R, ∃ ε α β t, I.MeetsAmbient δ ε ∧ D.SampleProfile P Q δ ε α β t ∧
        ∀ s b c, t b s = t c s) →
      ∀ p, I.StableRestriction p ↔ I.SupportedAt p

end Langlands.Stabilization.Geometric
