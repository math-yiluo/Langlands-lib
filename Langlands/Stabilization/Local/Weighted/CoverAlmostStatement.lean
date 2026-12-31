import Langlands.Stabilization.Local.Weighted.CoverConstantStatement
import Langlands.Stabilization.Local.Weighted.LeviHeightStatement

/-! # The almost compact constant term at a covering -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S M : SourceSpace F}

/-- Extension along the central factor in the inverse direction of III.3.1. -/
def ExtendsStar (C : CentralCoverChart G S) (φ : coverTests C.upstairs)
    (f : acTests G C.downstairs) : Prop :=
  ∀ z : C.Z, ∀ x ∈ C.upstairs, f.val.val (z.val * C.proj x) = φ.val x

/-- The height components of a normalized almost compact constant term. -/
def AlmostConstant [CharZero F] (L : SourceLevi G M) (laws : DescentLaws.{0})
    (x : (sourceChart G).almost.Q) (y : (sourceChart M).almost.Q) : Prop :=
  ∀ h, (sourceChart M).component h y =
    (sourceChart M).component h ((sourceChart M).ofCompact
      (L.constant laws ((sourceChart G).component (leviHeight L.L h) x)))

end CentralCoverChart
open CentralCoverChart

/-- MW III.3.2, the reverse passage commutes with constant terms.
The resulting almost compact class is uniquely determined by its height slices. -/
def CoverAlmostLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S M N : SourceSpace F}
    (C : CentralCoverChart G S) (D : CentralCoverChart M N)
    (L : SourceLevi G M) (K : SourceLevi S N) (laws : DescentLaws.{0}),
    C.LeviPassage D L K → C.RegularPassage → D.RegularPassage →
    (∃ V, D.Representatives V) → ∀ φ : coverTests C.upstairs,
    ∃ (ψ : coverTests D.upstairs) (f : acTests G C.downstairs) (g : acTests M D.downstairs),
      (∀ m, ψ.val m = K.L.chart.constant S.D.ω φ.val m) ∧
      K.constant laws (S.tests.classOf φ.val) = N.tests.classOf ψ.val ∧
      C.ExtendsStar φ f ∧ D.ExtendsStar ψ g ∧
      (∀ p : L.L.regular, acValue M p.val g.val = acValue G (L.L.ambient p) f.val) ∧
      ∀ y, AlmostConstant L laws ((sourceChart G).almost.classOf f.val) y ↔
        y = (sourceChart M).almost.classOf g.val

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.AlmostConstant
#check Langlands.Stabilization.Local.Weighted.CoverAlmostLaws

end Langlands.Stabilization.Local.Weighted
