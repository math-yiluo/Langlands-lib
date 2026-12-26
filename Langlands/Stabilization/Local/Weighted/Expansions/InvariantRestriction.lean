import Langlands.Stabilization.Local.Weighted.Expansions.ParabolicRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.RegularSpanning
import Langlands.Stabilization.Local.Weighted.Expansions.LeviPhiRestriction

/-! # Invariant restriction from parabolic data and compact induction -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm HarmonicAnalysis WeightedPadic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M H R : SourceSpace F}
  {L : SourceLevi X M} {K : SourceLevi H R}

/-- Identification of the two nonrecursive terms of the invariant formula
with the parabolic integral and the compact spectral map. -/
structure InvariantRealization {L : SourceLevi X M} (A : InvariantInputs L) where
  system : ParabolicSystem X M
  point : L.L.regular → ParabolicPoint system
  ambient : ∀ p, (point p).ambient = L.L.ambient p
  raw : ∀ (p : L.L.regular) (hp : M.tests.eval p.val ∈ sourceGeom M) f,
    A.J ⟨_, hp⟩ f = (point p).J f
  spectrum : ∀ l, LeviSpectrum (A.levis l).upper
  compact : ∀ l, A.φ l = (spectrum l).compactPhi

set_option maxHeartbeats 1600000 in
/-- The comparison hypotheses at one step of the invariant recursion. The
induction hypothesis on each proper Levi is confined to compact classes. -/
structure InvariantComparison (G : CompactInclusion X H) (N : CompactInclusion M R)
    (D : TestRestriction X H) {A : InvariantInputs L} {B : InvariantInputs K}
    (U : InvariantRealization A) (V : InvariantRealization B) where
  point : L.L.regular → K.L.regular
  levi : ∀ p, NeutralFactor N p.val (point p).val
  orbit : ∀ p, NeutralFactor G (U.point p).ambient (V.point (point p)).ambient
  parabolic : ParabolicInclusion G U.system V.system
  index : A.Λ ≃ B.Λ
  proper : ∀ l, TestRestriction (A.levis l).Y (B.levis (index l)).Y
  spectral : ∀ l, LeviPhiRestriction (U.spectrum l) (V.spectrum (index l)) D (proper l)
  separate : ∀ l, (U.spectrum l).S.TraceSeparates
  lower : ∀ l (p : L.L.regular) (hp : M.tests.eval p.val ∈ sourceGeom M)
    (hq : R.tests.eval (point p).val ∈ sourceGeom R) f,
    A.lower l ⟨_, hp⟩ ((sourceChart (A.levis l).Y).ofCompact ((proper l).res f)) =
      B.lower (index l) ⟨_, hq⟩ ((sourceChart (B.levis (index l)).Y).ofCompact f)

/-- Restriction in the coordinates of the two chosen group Haar measures. -/
def restrictMeasuredTest (D : TestRestriction X H) :=
  (HaarLine.testCoord X.D.dg X.tests.Q).symm.toLinearMap.comp
    (D.res.comp (HaarLine.testCoord H.D.dg H.tests.Q).toLinearMap)

/-- Pushforward in the dual Haar coordinates of the two Levis. -/
def pushRegularMeasured (L : SourceLevi X M) (K : SourceLevi H R)
    (P : regularGeom L →ₗ[ℂ] regularGeom K) :=
  (HaarLine.distCoord R.D.dg (regularGeom K)).symm.toLinearMap.comp
    (P.comp (HaarLine.distCoord M.D.dg (regularGeom L)).toLinearMap)

set_option maxHeartbeats 1500000 in
/-- III.2.7 with the Haar lines restored, using compact induction, the
coordinate-change result and the representation inputs at the proper Levis. -/
def InvariantRestrictionStatement : Prop :=
  HeightCoordinatesStatement.{0,0,0,0,0,0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M H R : SourceSpace F}
    (G : CompactInclusion X H) (N : CompactInclusion M R), (∀ g, ‖(M.D.ω g : ℂ)‖ = 1) →
    ∃ (D : TestRestriction X H) (P : TestRestriction M R),
      D.i = G.i ∧ D.j = G.j ∧ P.i = N.i ∧ P.j = N.j ∧
      ∀ {L : SourceLevi X M} {K : SourceLevi H R} {A : InvariantInputs L} {B : InvariantInputs K}
        (U : InvariantRealization A) (V : InvariantRealization B), InvariantComparison G N D U V →
        Nonempty (OrdinaryRestriction A B D P.res) ∧
        ∃ push : regularGeom L →ₗ[ℂ] regularGeom K,
          (∀ v, (push v).val = P.res.dualMap v.val) ∧
          (∀ v f, A.integral v.val (D.res f) = B.integral (push v).val f) ∧
          ∀ v f, measuredValue M X (regularGeom L) A.integral v (restrictMeasuredTest D f) =
            measuredValue R H (regularGeom K) B.integral (pushRegularMeasured L K push v) f

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InvariantRestrictionStatement
