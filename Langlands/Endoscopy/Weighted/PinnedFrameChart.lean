import Langlands.Endoscopy.Weighted.PinnedFrameAdjoint
import Langlands.Endoscopy.Weighted.PinnedFrameTransfer
import Langlands.Endoscopy.Weighted.PinnedGeometricJordan
import Langlands.Endoscopy.Weighted.PinnedShiftInertia

/-! # One splitting chart for a whole frame -/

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

open PinnedLevi.GeometricTarget.CompactFamily

/-- The pinned shift of the reference cover and its realizations in the
ambient adjoint groups of all the surviving twists. -/
structure Pinned where
  Z : Attached.PinnedShift (S := H.R.common) H.R.placement.lower H.B.base
  family : H.B.AdjointFamily Z

theorem pinned (Z : Attached.PinnedShift (S := H.R.common) H.R.placement.lower H.B.base)
    (ext : PinnedLeviExtensionStatement) (ch : Z.M.RationalChamber)
    (h : Z.Integral) (hl : H.B.Levels) : Nonempty H.Pinned := by
  obtain ⟨B⟩ := H.B.exists_adjointFamily Z ext ch h hl
  exact ⟨Z, B⟩

namespace Pinned
variable {H} (B : H.Pinned)

/-- One finite unramified field containing the integral splitting stages. -/
def field : FiniteGaloisIntermediateField F (SeparableClosure F) :=
  Finset.univ.sup (fun y : Fin H.n => (B.family.stage y).field)

theorem contains (y : Fin H.n) : (B.family.stage y).field ≤ B.field :=
  Finset.le_sup (f := fun z : Fin H.n => (B.family.stage z).field) (Finset.mem_univ y)

theorem unramified : B.field.toIntermediateField ≤ inertiaFixedField F := by
  let f := fun y : Fin H.n => (B.family.stage y).field
  suffices ∀ s : Finset (Fin H.n), (s.sup f).toIntermediateField ≤ inertiaFixedField F from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact bot_le (α := IntermediateField F (SeparableClosure F))
  | @insert x s hx ih =>
    rw [Finset.sup_insert]
    exact sup_le (B.family.stage x).unramified ih

/-- A chart of the common shifted class and readings at the individual
inclusions of the smaller Levi into the ambient group. -/
structure Reading where
  T₀ : CommGroupScheme (Spec (CommRingCat.of F))
  chart : B.Z.shift.PinnedChart T₀
  O : LocalField.TopologicalData F chart.L
  field : B.field.toIntermediateField ≤
    (IsScalarTower.toAlgHom F chart.L (SeparableClosure F)).fieldRange
  roots : chart.RootConditions
  read : ∀ y : Fin H.n, ShiftedClass.ExponentialRow.LeviReading chart
    (B.family.square y).position.row A.m roots

namespace Reading
variable {B} (C : B.Reading)

def transfer (y : Fin H.n) : H.TransferAt y where
  square := B.family.square y
  transfer :=
    { T₀ := C.T₀
      chart := C.chart
      face := B.family.face y
      O := C.O
      integral := (B.family.stage y).atStage C.O
        ((FiniteGaloisIntermediateField.le_iff _ _ |>.mp (B.contains y)).trans C.field)
      roots := C.roots
      read := C.read y }

def twists := H.twists C.transfer

/-- The first pinning and the test on the dual parameter use only the
common chart. The integral model of any one twist can test the lower torus. -/
theorem ramified (ht : PinnedTorsionCoordinatesStatement)
    (hz : IsEmpty (A.L.PositionedDiagram A.q I)) (T₀ : RegularDiagramFibre A.C.O A.point)
    (J₀ : A.L.JordanPinning A.q I B.Z.shift.m) (hc : B.Z.shift.n.RationalChamber)
    (hr : C.chart.target.NeutralRoots) : C.twists.Ramified where
  chamber _ := J₀.chamber
  source y := (B.family.square y).position.shifted_split hc
  ramified _ := A.L.ramified_of_no_position A.q A.pin A.norms ht T₀ J₀ hz
  roots _ := hr

theorem geometric (ht : PinnedTorsionCoordinatesStatement) (hs : DiagramTwistedSupportStatement)
    (hz : IsEmpty (A.L.PositionedDiagram A.q I)) (hc : B.Z.shift.n.RationalChamber)
    {p : DiagramOriginalPosition A.T} {s : (p.original A.J.action).datum.Y →+ Additive ℂˣ}
    (he : (p.original A.J.action).ReferenceEndoscopy s) {y : Fin H.n}
    (G : A.L.GeometricJordan A.q p s I (C.transfer y).transfer) :
    C.twists.Ramified :=
  C.ramified ht hz G.place.fibre G.pin hc (G.neutral he hs)

/-- If the family has no integral position, a single geometric Jordan
comparison suffices for the transferred sum on the original row. -/
theorem transferred_zero (ht : PinnedTorsionCoordinatesStatement)
    (hs : DiagramTwistedSupportStatement) (hz : IsEmpty (A.L.PositionedDiagram A.q I))
    (hc : B.Z.shift.n.RationalChamber)
    {p : DiagramOriginalPosition A.T} {s : (p.original A.J.action).datum.Y →+ Additive ℂˣ}
    (he : (p.original A.J.action).ReferenceEndoscopy s) {y : Fin H.n}
    (G : A.L.GeometricJordan A.q p s I (C.transfer y).transfer) :
    (P.sums j).transferred = 0 :=
  (C.geometric ht hs hz hc he G).zero

end Reading
end Pinned
end IntegralFrame
end PinnedArgument
end Langlands.Endoscopy.Weighted.Unramified
