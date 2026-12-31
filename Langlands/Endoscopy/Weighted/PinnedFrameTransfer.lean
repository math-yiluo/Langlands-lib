import Langlands.Endoscopy.Weighted.PinnedIntegralFrame
import Langlands.Endoscopy.Weighted.PinnedFrameCoverDomain
import Langlands.Endoscopy.Weighted.PinnedKostantFaces

/-! # Local transfer on the surviving twists of an integral frame -/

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

namespace IntegralFrame
variable {A} {I : DiagramJordan A.D A.point} (H : A.IntegralFrame I)

/-- A covering square with the local comparison data for its exponential position. -/
structure TransferAt (y : Fin H.n) where
  square : H.B.CoverSquare y
  transfer : square.position.FullTransfer

/-- The lower rows and the measures come from the fixed frame and pinned argument. -/
def twists (B : ∀ y, H.TransferAt y) : FullTwists.{v,e,a,b,d,0} P j :=
  { D := A.D, G := A.G, X := A.X, B := A.B, U := A.U, m := A.m, V := A.V,
    T := A.T, E := A.E, W := A.W, I := A.J, K := A.K, neutral := A.neutral,
    n := H.n, J := H.X, classes := Fintype.ofFinite H.X, S := H.family.classes,
    position := fun y => (B y).square.position, transfer := fun y => (B y).transfer }

variable {H} {y : Fin H.n} (B : H.TransferAt y)

/-- Additional data used when the torsion part has no integral position. -/
structure TransferAt.Inertia where
  pin : A.L.JordanPinning A.q I B.square.position.shift.m
  split : B.square.position.shift.n.UnramifiedTorus
  roots : B.transfer.chart.target.NeutralRoots

end IntegralFrame

/-- A hit only needs the inertia comparison if positioning fails. -/
def InertialTransfers : Prop :=
  ∀ (I : DiagramJordan A.D A.point) (H : A.HitFrame I),
    IsEmpty (A.L.PositionedDiagram A.q I) →
      ∀ y, ∃ B : H.integralFrame.TransferAt y, Nonempty B.Inertia

variable {A}

theorem InertialTransfers.frameTransfers (h : A.InertialTransfers) : A.FrameTransfers := by
  intro I H hi
  refine ⟨H.B.base_regular, fun y => ?_⟩
  obtain ⟨B, ⟨D⟩⟩ := h I H hi y
  exact ⟨B.square.chart, B.transfer, D.pin, D.split, D.roots⟩

section Positioned
open SimultaneousTransfer CentralProjection
universe u l z a' b' i' j' k
variable {E₀ : Type} [Field E₀] [ValuativeRel E₀] {U₀ : ModelField E₀} [CharZero U₀.F]
  {Q : InducedRegular.{a,b,d,0,e,0} U₀.F} {q : Q.L.rows.regular}
  {A₀ : PinnedArgument.{v,e,a,b,d} Q q} {I : DiagramJordan A₀.D A₀.point}
  (H : A₀.IntegralFrame I) {p : ℕ} (C : CompactLieData.{0,u,l,z,a',b',i',j',k} U₀ p)

namespace IntegralFrame

/-- At an integral position, the matching and the hyperspecial lifts are
shared across the twists. Face charts are taken in the original row divided
by the volume of the pinned ambient measures. -/
structure Calibrated where
  original : DiagramOriginalPosition A₀.T
  matching : A₀.L.MatchingDescent A₀.q A₀.pin original I
  lifts : A₀.L.HyperspecialLifts A₀.pin
  localData : ∀ y, H.TransferAt y
  faces : ∀ y, ((H.twists localData).transfer y).KostantFaces A₀.W.normalized C
  charts : ∀ y, ((faces y).barred (matching.hyperspecialRow A₀.norms lifts)).StandardCharts
    (H.twists localData).neutral

namespace Calibrated
variable {H C} (D : H.Calibrated C)

def hyperspecial : (H.twists D.localData).Hyperspecial C where
  row := D.matching.hyperspecialRow A₀.norms D.lifts
  faces := D.faces
  charts := D.charts

theorem transferred : (Q.sums q).transferred = ((H.twists D.localData).factor : ℂ) * C.ordinary :=
  D.hyperspecial.transferred

end Calibrated
end IntegralFrame
end Positioned
end PinnedArgument
end Langlands.Endoscopy.Weighted.Unramified
