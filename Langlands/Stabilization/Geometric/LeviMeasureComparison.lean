import Langlands.Stabilization.Geometric.LeviVolumeProfile

/-! # When induced volumes give comparison of regular stable sums -/

noncomputable section
open Langlands.Global
open scoped Classical NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction LeviInduction.Integration
attribute [local instance] partTopology GlobalCentralTorus.domain_group

/-- A volume profile gives the comparison scalar precisely when its
positive factors agree. On a detecting family this reduces stable
restriction to the support of unipotent induction. -/
def LeviMeasureComparisonStatement : Prop :=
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
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (C : A.T.space →ₗ[ℂ] I.M.T.space), D.RepresentsOn h Set.univ C →
    I.AdjointIdentity C → I.M.T.ApproximatesSmooth →
    (∀ f : I.M.T.space, SmoothOnDomain I.M.Z I.M.V f.val ∧ CompactSupportMod I.M.Z I.M.V f.val) →
    I.M.D.RegularNormalization → A.D.RegularNormalization →
    (∀ (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V),
      I.MeetsAmbient δ ε →
      (∃ α β q, D.VolumeProfile h δ ε α β q) ∧
      ∀ α β q, D.VolumeProfile h δ ε α β q →
        (∀ l : ℂ, (∀ f g, I.constantTerm f g →
          I.M.D.regularStableSum δ g = l * A.D.regularStableSum ε f) ↔
          ∀ b : ↥δ.orbits, (α : ℂ) * l = ((q b : ℝ) : ℂ) * (β : ℂ)) ∧
        ((∃ l : ℂ, ∀ f g, I.constantTerm f g →
          I.M.D.regularStableSum δ g = l * A.D.regularStableSum ε f) ↔
          ∀ b c, q b = q c)) ∧
    ∀ R : Set (I.M.ζ.RegularStableClass I.M.V),
      (∀ g, (∀ δ ∈ R, I.M.D.regularStableSum δ g = 0) → g ∈ I.M.D.stablyNull) →
      (∀ δ ∈ R, ∃ ε α β q, I.MeetsAmbient δ ε ∧ D.VolumeProfile h δ ε α β q ∧
        ∀ b c, q b = q c) →
      ∀ p, I.StableRestriction p ↔ I.SupportedAt p

end Langlands.Stabilization.Geometric
