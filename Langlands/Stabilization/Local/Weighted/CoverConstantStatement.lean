import Langlands.Stabilization.Local.Weighted.CoverLeviQuotientStatement
import Langlands.Stabilization.Local.Weighted.CoverClassesStatement

/-! # Central covering and the compact constant term -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S M N : SourceSpace F}

/-- The geometric support condition on the integration coordinates in a constant term. -/
def ParabolicSupport (L : SourceLevi G M) (V : Set (rationalPoints G.G))
    (W : Set (rationalPoints M.G)) : Prop :=
  ∀ m (u : L.L.chart.U) (k : L.L.chart.K),
    (rationalTwist G.α).conj k.val ((rationalTwist G.α).right (L.L.chart.j m) u.val) ∈ V →
      m ∈ W

/-- Untwisted inclusions and compatible neighborhoods in III.3.2. -/
structure LeviPassage (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N) : Prop extends C.LeviSquare D L K where
  origin : L.L.z = 1
  starOrigin : K.L.z = 1
  star : ∀ x, x ∈ D.upstairs ↔ K.L.chart.i x ∈ C.upstairs
  baseSupport : ParabolicSupport L C.downstairs D.downstairs
  starSupport : ParabolicSupport K C.upstairs D.upstairs

end CentralCoverChart
open CentralCoverChart

/-- MW III.3.2, compatibility of the normalized average with compact
constant terms, in the common Haar coordinates of the two source Levis. -/
def CoverConstantLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N) (laws : DescentLaws.{0}),
    C.LeviPassage D L K → C.RegularPassage → D.RegularPassage →
    (∀ p : L.L.regular, D.doubleCount (torus M p.val) =
      C.doubleCount (torus G (L.L.ambient p))) ∧
    ∀ V, D.Representatives V → ∀ f : coverTests C.downstairs,
      ∃ (g : coverTests D.downstairs) (φ : coverTests C.upstairs) (ψ : coverTests D.upstairs),
        (∀ m, g.val m = L.L.chart.constant G.D.ω f.val m) ∧
        L.constant laws (G.tests.classOf f.val) = M.tests.classOf g.val ∧
        (∀ x, φ.val x = C.average (V.map ⟨L.L.chart.i,L.L.chart.inj⟩) f.val x) ∧
        (∀ y, ψ.val y = D.average V g.val y) ∧
        K.constant laws (S.tests.classOf φ.val) = N.tests.classOf ψ.val

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.LeviPassage
#check Langlands.Stabilization.Local.Weighted.CoverConstantLaws

end Langlands.Stabilization.Local.Weighted
