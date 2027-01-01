import Langlands.Stabilization.Local.Weighted.CoverStableClassStatement

/-! # Stable orbital integrals in a central covering chart -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

/-- Sum of discriminant-normalized orbital forms for an ordinary stable class. -/
def stableValue {p : Regular X.α} (R : StableRepresentatives X.α p) :
    SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] ℂ :=
  ∑ r ∈ R.reps, X.D.normalized X.d r

/-- The same sum on an almost compact test, evaluated by the respective height slices. -/
def stableAC {p : Regular X.α} (R : StableRepresentatives X.α p)
    (f : (twistedHeight X.α).ac) : ℂ :=
  ∑ r ∈ R.reps, acValue X r f

end CentralCoverChart
open CentralCoverChart

/-- The two equalities of MW III.3.5 on supported compact tests and their
almost compact extensions, for any transversals of the regular stable classes. -/
def CoverStableOrbitLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F} (C : CentralCoverChart G S),
    C.RegularPassage → C.StableChart → G.D.ω = 1 → G.D.Coherent → S.D.Coherent →
    (∀ r : Regular G.α, r.val ∈ C.downstairs → torus G r = (rationalTwist G.α).centralizer r.val) →
    ∀ U, C.Representatives U → ∀ (a : Regular S.α) (p : Regular G.α), a.val ∈ C.upstairs →
    ∀ (A : StableRepresentatives S.α a) (R : StableRepresentatives G.α p),
    (p.val = C.proj a.val →
      ∀ (f : coverTests C.downstairs) (φ : coverTests C.upstairs),
        (∀ x, φ.val x = C.average U f.val x) → stableValue S A φ.val = stableValue G R f.val) ∧
    (∀ z : C.Z, p.val = z.val * C.proj a.val →
      ∀ (φ : coverTests C.upstairs) (f : acTests G C.downstairs),
        (∀ w : C.Z, ∀ x ∈ C.upstairs, f.val.val (w.val * C.proj x) = φ.val x) →
        stableValue S A φ.val = stableAC G R f.val)

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.stableValue
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.stableAC
#check Langlands.Stabilization.Local.Weighted.CoverStableOrbitLaws
end Langlands.Stabilization.Local.Weighted
