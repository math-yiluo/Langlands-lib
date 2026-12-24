import Langlands.Endoscopy.SimultaneousTransfer.FiniteChanges
import Langlands.Endoscopy.SimultaneousTransfer.GeometricTransfer
import Langlands.Endoscopy.SimultaneousTransfer.NormDensityProof

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

universe u w z z'
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)
local notation "R" => normDensity.laws
local notation "d" => normDensity.laws.toDescentLaws

/-- Local existence data with regular inversion tested on changes of cycles. -/
structure CyclePatches where
  T : Type z
  [topology : TopologicalSpace T]
  [hausdorff : T2Space T]
  [compact : LocallyCompactSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  chart : Z.ClassChart T
  coherent : Z.X.D.Coherent
  compat : Z.Compatible
  tests : Z.CycleTests
  cover : ∀ e, (chart.parameters e).Covered.{u,w,z}
  reverse : chart.ReversePatches R (chart.topExists fun e =>
    (chart.parameters e).germs_of_covered (cover e) (R).locallyConstant)

attribute [instance] CyclePatches.topology CyclePatches.hausdorff CyclePatches.compact
  CyclePatches.zeroDim

def CyclePatches.patches {Z : LocalFamily.{u,w} F} (A : Z.CyclePatches.{u,w,z}) :
    Z.EllipticPatches.{u,w,z} R where
  T := A.T
  chart := A.chart
  coherent := A.coherent
  compat := A.compat
  characters := A.tests.characters
  cover := A.cover
  reverse := A.reverse

/-- Chart and cycle data on the ambient family and the representative Levi families. -/
structure CycleTransfer where
  ambient : Z.CyclePatches.{u,w,z}
  tower : Z.LeviTowers
  source : tower.SourceCharts
  target : tower.TargetCharts
  extension : tower.PatchesAtElliptic ambient.coherent d ambient.patches.data.parameter
  levi : ∀ p ∈ tower.reps, ∃ M : LocalFamily.{u,w} F,
    Nonempty (M.CyclePatches.{u,w,z}) ∧ Nonempty (Z.LeviRows d
      (tower.chartGrading ambient.coherent d) p M)

namespace CycleTransfer
variable {Z} (C : Z.CycleTransfer.{u,w,z})

def geometric : Z.GeometricTransfer.{u,w,z} R where
  ambient := C.ambient.patches
  tower := C.tower
  source := C.source
  target := C.target
  extension := C.extension
  levi := by
    intro p hp
    obtain ⟨M, ⟨A⟩, h⟩ := C.levi p hp
    exact ⟨M, ⟨A.patches⟩, h⟩

variable (ss : LeviSemisimpleDescentStatement.{u}) (rows : LocalRowComparisonStatement.{u,w})

include C ss rows in
theorem nonarchimedean : NonarchimedeanStatement (Z.diagram d) (Z.rows d) :=
  C.geometric.nonarchimedean ss rows

/-- The linear equivalence on the actual orbital quotients, in Haar coordinates. -/
def equiv : Z.X.tests.Q ≃ₗ[ℂ] (Z.diagram d).simultaneous := C.geometric.equiv ss rows

theorem project (x : Z.X.tests.Q) :
    (Z.diagram d).projection (C.equiv ss rows x) = C.geometric.transfer x :=
  C.geometric.project ss rows x

theorem transfers : (Z.diagram d).Transfers (Z.rows d)
    ((Z.diagram d).projection.comp (C.equiv ss rows).toLinearMap) := by
  have he : (Z.diagram d).projection.comp (C.equiv ss rows).toLinearMap = C.geometric.transfer :=
    LinearMap.ext (C.project ss rows)
  rw [he]
  exact Z.transfers d _

/-- The equations for the projected rows determine all the proper coordinates as well. -/
theorem unique (e : Z.X.tests.Q ≃ₗ[ℂ] (Z.diagram d).simultaneous)
    (h : (Z.diagram d).Transfers (Z.rows d) ((Z.diagram d).projection.comp e.toLinearMap)) :
    e = C.equiv ss rows := by
  apply LinearEquiv.ext
  intro x
  apply projectionInjective _ (Z.covers d)
  rw [C.project ss rows]
  exact LinearMap.congr_fun (Z.unique d C.geometric.ambient.data.top _ h) x

theorem independent (B : Z.CycleTransfer.{u,w,z'}) : C.equiv ss rows = B.equiv ss rows :=
  B.unique ss rows _ (C.transfers ss rows)

theorem inverse_levi (y : (Z.diagram d).simultaneous)
    (p : Z.Proper) (i : Z.Plus) (h : Z.label i = some p) :
    (Z.lower p i h).transfer d (C.geometric.lower p i h)
      ((Z.sourceLevi p).constant d ((C.equiv ss rows).symm y)) = y.val i :=
  C.geometric.inverse_levi ss rows y p i h

theorem constant_term (x : Z.X.tests.Q) (p : Z.Proper) (i : Z.Plus) (h : Z.label i = some p) :
    (Z.lower p i h).transfer d (C.geometric.lower p i h)
      ((Z.sourceLevi p).constant d x) = (C.equiv ss rows x).val i := by
  have he := C.inverse_levi ss rows (C.equiv ss rows x) p i h
  rw [LinearEquiv.symm_apply_apply] at he
  exact he

theorem cuspidal_iff (x : Z.X.tests.Q) :
    x ∈ (Z.diagram d).cuspidal ↔ ∀ p i, Z.label i = some p → (C.equiv ss rows x).val i = 0 := by
  have he := C.geometric.inverse_cuspidal ss rows (C.geometric.equiv ss rows x)
  rw [LinearEquiv.symm_apply_apply] at he
  exact he

end CycleTransfer
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
