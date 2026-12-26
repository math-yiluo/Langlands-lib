import Langlands.Stabilization.Local.TwistedCentralGeom

/-! # The ordinary compact term on stable auxiliary inputs -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {B : CentralTower Y N}
  {D : PointFamily.{w} B.levi} {S : CompactSystem (fun g => (B.W g).space.tests)}
  {H : PointLaws D S}

/-- Use individual regular orbital forms on the character tests, before stable summation. -/
def auxOrdinary (Y : StableSpace F) : Tests.{0,0} where
  Test := Y.E.testSpace Y.S.χ
  haar := measureFrame
  Index := Regular Y.φ
  orbital := Y.S.normalized Y.s

/-- Compact realizations of the tests cut to the height of a point of the upper Levi. -/
structure AuxiliaryCuts (Y : StableSpace F) where
  cut : rationalPoints Y.J → Y.E.testSpace Y.S.χ → SchwartzBruhat (rationalPoints Y.J)
  formula : ∀ p u x, cut p u x = HeightChart.point ((twistedHeight Y.φ).height p)
    ((twistedHeight Y.φ).height x) * u.val x

namespace AuxiliaryCuts
variable (C : AuxiliaryCuts Y) (P : PointMeasures D)

/-- The unweighted geometric projection on finite presentations, II.1.10(3). -/
def project : (rationalPoints Y.J →₀ ℂ) →ₗ[ℂ] (Y.E.testSpace Y.S.χ → ℂ) :=
  Finsupp.linearCombination ℂ (fun p u =>
    (P.generator p).val (B.U.space.tests.classOf (C.cut p u)))

def represents (d : stableGeom Y) (c : rationalPoints Y.J →₀ ℂ) : Prop :=
  ∀ u, C.project P c u = d.val (Y.tests.classOf u)

/-- Unweighted projection, support lifting and comparison of regular orbit measures. -/
structure Descent : Prop where
  relations : ∀ c, C.project P c = 0 → P.combine c ∈ B.relations P
  lift : ∀ d O, StableSupport Y d O → ∃ c K, C.represents P d c ∧
    Carried (M := B.U.space) (P.combine c) K ∧ Y.E.project '' K ⊆ closure O
  regular : ∀ g (p : Regular (B.V g).φ), ∃ a : ℂ, a ≠ 0 ∧
    ∀ (b : HeightImage (B.V g).φ → ℂ), (Function.support b).Finite →
      ∀ (u : B.TestsAt g) (v : SchwartzBruhat (rationalPoints (B.V g).J)),
        (∀ x, v x = b ((twistedHeight (B.V g).φ).height x) * u.val x) →
        (B.W g).space.tests.orbital p v =
          a * b ((twistedHeight (B.V g).φ).height p.val) * (B.V g).S.normalized (B.V g).s p u

end AuxiliaryCuts

def CentralTower.Laws.Evaluates (A : CentralTower.Laws H) (P : PointMeasures D)
    (C : AuxiliaryCuts Y) (g : N)
    (J : stableGeom Y →ₗ[ℂ] Dist (auxOrdinary (B.V g))) : Prop :=
  ∀ d c, C.represents P d c → ∀ u : B.TestsAt g,
    J d ((auxOrdinary (B.V g)).classOf u) = c.sum (fun p r => r * A.average g u p)

def TwistedCentralStableStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F},
    (∃ π : (auxOrdinary Y).Q →ₗ[ℂ] Y.tests.Q, Function.Surjective π ∧
      ∀ u, π ((auxOrdinary Y).classOf u) = Y.tests.classOf u) ∧
    ∀ {N : Type} [PartialOrder N] [Fintype N] {B : CentralTower Y N}
      {D : PointFamily.{w} B.levi} {S : CompactSystem (fun g => (B.W g).space.tests)}
      {H : PointLaws D S} (A : CentralTower.Laws H) (P : PointMeasures D)
      (C : AuxiliaryCuts Y), P.Presentation → C.Descent P → ∀ g,
      ∃ J : stableGeom Y →ₗ[ℂ] Dist (auxOrdinary (B.V g)), A.Evaluates P C g J ∧
        (∀ J', A.Evaluates P C g J' → J' = J) ∧
        ∀ f, ∃ Ω : Set (rationalPoints Y.H), IsCompact Ω ∧
          ∀ d O, StableSupport Y d O →
            Disjoint O (saturation (Conjugators (rationalTwist Y.θ)) Ω) → J d f = 0

end Langlands.Stabilization.Local.Twisted
