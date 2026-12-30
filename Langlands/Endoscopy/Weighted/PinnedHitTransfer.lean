import Langlands.Endoscopy.Weighted.PinnedHitFrame
import Langlands.Endoscopy.Weighted.PinnedHitPosition

/-! # Inertia cancellation from local transfers at a hit on the unit -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped ValuativeRel CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
attribute [local instance] affineSource affineTarget affineEndo affineFixed

universe v e a b d
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {P : InducedRegular.{a,b,d,0,e,0} F}
  {j : P.L.rows.regular}
namespace PinnedArgument
attribute [instance] affG
variable (A : PinnedArgument.{v,e,a,b,d} P j)

namespace HitFrame
variable {A} {I : DiagramJordan A.D A.point} (H : A.HitFrame I)

/-- Transfer and inertia data in a single attached centralizer. The
exponential position is computed from the common covering representatives. -/
structure LocalTransfer (hr : H.B.BaseRegular) (y : Fin H.n) where
  chart : H.B.CompatibleChart y
  transfer : (chart.position hr).FullTransfer
  pin : A.L.JordanPinning A.q I (chart.position hr).shift.m
  split : (chart.position hr).shift.n.UnramifiedTorus
  roots : transfer.chart.target.NeutralRoots

/-- Use the full set of surviving twists and the lower Levi rows
constructed by descent from the hit. -/
def inertiaFamily (hr : H.B.BaseRegular) (R : ∀ y, H.LocalTransfer hr y) :
    A.L.InertiaFamily.{a,b,d,e,v,0} A.q I where
  n := H.n
  X := H.X
  finite := Fintype.ofFinite H.X
  S := H.family.classes
  A₁ y := (R y).chart.position hr
  R₁ y := (R y).transfer
  pin y := (R y).pin
  split y := (R y).split
  roots y := (R y).roots

end HitFrame

/-- Only a decomposition at an actual hit with no integral position
requires a regular base vector and local transfer data. -/
def FrameTransfers : Prop :=
  ∀ (I : DiagramJordan A.D A.point) (H : A.HitFrame I),
    IsEmpty (A.L.PositionedDiagram A.q I) →
      ∃ hr : H.B.BaseRegular, ∀ y, Nonempty (H.LocalTransfer hr y)

theorem frame_exclusion (ht : PinnedTorsionCoordinatesStatement) (tr : A.FrameTransfers)
    (h : ¬ A.Supported) : FullExclusion.{v,e,a,b,d,0} P j := by
  intro i k hk g hg
  have hx := A.L.pair k (P.L.p i) (P.L.q j.val) hk
  obtain ⟨I, H, -⟩ := A.hit_decomposition (A.row.complete (P.L.p i) hx) ⟨g, hg⟩
  obtain ⟨T⟩ := H.regular
  have hz : IsEmpty (A.L.PositionedDiagram A.q I) :=
    not_nonempty_iff.mp fun hI => h ((A.supported_iff T).mpr ⟨I, hI⟩)
  obtain ⟨hr, hR⟩ := tr I H hz
  let family := H.inertiaFamily hr (fun y => Classical.choice (hR y))
  exact ⟨A.twists family, A.ramified ht h T family⟩

theorem zero_of_frame_transfers (ht : PinnedTorsionCoordinatesStatement) (tr : A.FrameTransfers)
    (h : ¬ A.Supported) : (P.sums j).transferred = 0 :=
  (A.frame_exclusion ht tr h).zero

end PinnedArgument
end Langlands.Endoscopy.Weighted.Unramified
