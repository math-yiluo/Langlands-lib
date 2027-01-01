import Langlands.Stabilization.Local.Weighted.CoverStableOrbitStatement
import Langlands.Stabilization.Local.Weighted.SourceStability

/-! # Passage through the covering on stable test classes -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (R : StableSource X)
  (V : Set (rationalPoints X.G))

/-- Stable regular coordinates of a supported compact test. -/
def stableColumns : coverTests V →ₗ[ℂ] (Regular X.α → ℂ) :=
  (LinearMap.pi (stableRow X.tests (sourceRows X R))).comp
    (X.tests.classOf.comp (coverTests V).subtype)

/-- Stable regular coordinates of a supported almost compact test. -/
def stableACColumns : acTests X V →ₗ[ℂ] (Regular X.α → ℂ) :=
  (LinearMap.pi fun p : Regular X.α =>
    ∑ r ∈ (R.classes p).reps, (X.D.normalized X.d r).comp
      ((twistedHeight X.α).slice ((twistedHeight X.α).height r.val))).comp (acTests X V).subtype

/-- Stable test quotient on the chart, realized by its coordinates. -/
abbrev stableClasses := LinearMap.range (stableColumns R V)

/-- Almost compact analogue of the stable test quotient. -/
abbrev stableACClasses := LinearMap.range (stableACColumns R V)

def toStable : coverTests V →ₗ[ℂ] stableClasses R V := (stableColumns R V).rangeRestrict

def toStableAC : acTests X V →ₗ[ℂ] stableACClasses R V := (stableACColumns R V).rangeRestrict

end CentralCoverChart
open CentralCoverChart

/-- Descent of averaged restriction and central extension to stable quotients
as in MW III.3.5, with the almost compact target for the extension. -/
def CoverStableQuotientLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F} (C : CentralCoverChart G S),
    C.RegularPassage → C.StableChart → (∃ U, C.Representatives U) →
    (∀ r : Regular G.α, r.val ∈ C.downstairs → torus G r = (rationalTwist G.α).centralizer r.val) →
    ∀ (R : StableSource G) (A : StableSource S),
    (∃! P : stableClasses R C.downstairs →ₗ[ℂ] stableClasses A C.upstairs,
      ∀ U, C.Representatives U → ∀ (f : coverTests C.downstairs) (φ : coverTests C.upstairs),
        (∀ x, φ.val x = C.average U f.val x) →
        P (toStable R C.downstairs f) = toStable A C.upstairs φ) ∧
    (∃! L : stableClasses A C.upstairs →ₗ[ℂ] stableACClasses R C.downstairs,
      ∀ (φ : coverTests C.upstairs) (f : acTests G C.downstairs),
        (∀ z : C.Z, ∀ x ∈ C.upstairs, f.val.val (z.val * C.proj x) = φ.val x) →
        L (toStable A C.upstairs φ) = toStableAC R C.downstairs f)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.stableColumns
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.stableACColumns
#check Langlands.Stabilization.Local.Weighted.CoverStableQuotientLaws
end Langlands.Stabilization.Local.Weighted
