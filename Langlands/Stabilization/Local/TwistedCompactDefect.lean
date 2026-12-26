import Langlands.Stabilization.Local.TwistedProjected
import Langlands.Stabilization.Local.TwistedParameters
import Langlands.Stabilization.Local.TwistedPatching

/-! # The compact correction to the exterior comparison on geometric distributions -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F}

/-- Ordinary point integrals and the stable rows in the ambient transfer sums.
Only the Levi parameter is shared between the source and its transfer data. -/
structure CompactModels (S : LinkData C (fun g => chart (G g))) (A : StableCoordinates M) where
  levi : ∀ g, SourceLevi (G g) M
  regular : ∀ g, L.L.regular ⊆ (levi g).L.regular
  geometry : ∀ g, Geometry (levi g)
  equi : ∀ g, (geometry g).Equi
  integral : ∀ p g f, S.J p g f =
    (geometry g).raw (equi g) ⟨p.val, regular g p.property⟩ f
  target : ∀ i, StableParameter (C.E.levi i).Y.E A.param.T
  matching : MatchingLabels C.E A.param.P target
  rows : C.E.rows
  projected : ∀ i, ProjectedRows.{w} (C.E.ambient i) (rows i)
  individual : ∀ i, ∀ d ∈ stableGeom (C.E.levi i).Y,
    S.individual i d = (C.E.ambient i).individual (rows i) d

def TwistedCompactDefectStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {t : LocalTriplet X} {L : SourceLevi X M} {C : ComparisonInputs t L}
    {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
    {G : N → SourceSpace F} (S : LinkData C (fun g => chart (G g)))
    (A : StableCoordinates M) (B : StableCoordinates X) (_R : CompactModels.{w} S A),
    (∀ f : X.tests.Q, ∃ K : Set A.param.T, IsCompact K ∧
      ∀ p : L.L.regular, A.coord.index p.val ∉ K →
        S.cI p ⊤ (S.top f) = 0 ∧ S.cIE (M.tests.eval p.val) f = 0) ∧
    ∀ (I : ComparisonDomain) (J : GermPairDomain),
    LocalInductionHypotheses (ComparisonAssertion I) t L →
    LocalInductionHypotheses (GermPairAssertion J) t L →
    (∀ dim : TwistedDimensionStatement.{0}, Expansions dim C I J A B) →
    let θ := S.ordinaryTheta - S.endoscopicTheta
    ∃ u : tests t B.param.P.value →ₗ[ℂ] M.tests.Test,
      ∀ f : tests t B.param.P.value,
        epsilon C B.coord f = θ f.val + (sourceChart M).ofCompact (M.tests.classOf (u f)) ∧
        (∀ δ ∈ sourceGeom M,
          Function.HasFiniteSupport (fun a => δ.comp ((sourceChart M).component a)) ∧
          C.E.integral C.stable δ f.val - C.invariant.integral δ f.val =
            (∑ᶠ a, δ.comp ((sourceChart M).component a)) (θ f.val) + δ (M.tests.classOf (u f))) ∧
        ∃ Ω : Set (rationalPoints M.G), IsCompact Ω ∧
          ∀ d O, Carried (M := M) d O →
            Disjoint O (saturation (Conjugators (rationalTwist M.α)) Ω) →
            C.E.integral C.stable d.val f.val - C.invariant.integral d.val f.val =
              (∑ᶠ a, d.val.comp ((sourceChart M).component a)) (θ f.val)

end Langlands.Stabilization.Local.Twisted
