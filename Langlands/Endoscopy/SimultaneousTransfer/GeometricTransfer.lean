import Langlands.Endoscopy.SimultaneousTransfer.TowerCriterion
import Langlands.Endoscopy.SimultaneousTransfer.ReversePatches
import Langlands.Endoscopy.SimultaneousTransfer.LeviRows

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F) (R : RowLaws.{u})

/-- The same elliptic calculation, with regular or singular patches, on
both the ambient family and the representative Levi families. -/
structure EllipticPatches where
  T : Type z
  [topology : TopologicalSpace T]
  [hausdorff : T2Space T]
  [compact : LocallyCompactSpace T]
  [zeroDim : ZeroDimensionalSpace T]
  chart : Z.ClassChart T
  coherent : Z.X.D.Coherent
  compat : Z.Compatible
  characters : ∀ p ∈ Z.essential, ∃ B : Z.CharacterRows.{u,w,w}, p.val ∈ Z.fiber (B.row 0)
  cover : ∀ e, (chart.parameters e).Covered.{u,w,z}
  reverse : chart.ReversePatches R (chart.topExists fun e =>
    (chart.parameters e).germs_of_covered (cover e) R.locallyConstant)

attribute [instance] EllipticPatches.topology EllipticPatches.hausdorff EllipticPatches.compact
  EllipticPatches.zeroDim

def EllipticPatches.data {Z : LocalFamily.{u,w} F} {R : RowLaws.{u}}
    (P : Z.EllipticPatches.{u,w,z} R) : Z.EllipticData.{u,w,z} R where
  T := P.T
  chart := P.chart
  forward e := (P.chart.parameters e).germs_of_covered (P.cover e) R.locallyConstant
  reverse := P.reverse.germs P.compat
  blocks := Z.blocks_of_characterRows P.characters

/-- The local analytic and geometric inputs without separate existence
assumptions for the transfers on the proper pair coordinates. -/
structure GeometricTransfer where
  ambient : Z.EllipticPatches.{u,w,z} R
  tower : Z.LeviTowers
  source : tower.SourceCharts
  target : tower.TargetCharts
  extension : tower.PatchesAtElliptic ambient.coherent R.toDescentLaws ambient.data.parameter
  levi : ∀ p ∈ tower.reps, ∃ M : LocalFamily.{u,w} F,
    Nonempty (M.EllipticPatches.{u,w,z} R) ∧ Nonempty (Z.LeviRows R.toDescentLaws
      (tower.chartGrading ambient.coherent R.toDescentLaws) p M)

namespace GeometricTransfer
variable {Z R} (C : Z.GeometricTransfer.{u,w,z} R)

abbrev grading := C.tower.chartGrading C.ambient.coherent R.toDescentLaws

include C in
theorem lower : Z.LowerExists := by
  intro p i h
  obtain ⟨M, ⟨P⟩, ⟨L⟩⟩ := C.levi p (C.tower.representative p i h)
  exact L.lower P.data.top ⟨i, h⟩

abbrev layers := Z.layers R.toDescentLaws C.grading C.lower
abbrev transfer := Z.transfer R.toDescentLaws C.ambient.data.top

theorem pieces : C.layers.ProperDetection ∧ C.layers.ProperLifting := by
  apply properPieces.{u,u,w,z} _ C.layers
  intro p hp
  obtain ⟨M, ⟨P⟩, ⟨L⟩⟩ := C.levi p hp
  let D : Z.ProperData.{u,w,z} R C.grading C.lower p :=
    ⟨M, P.coherent, P.data, L.action P.data.top C.lower⟩
  exact ⟨D.toLeviData⟩

variable (ss : LeviSemisimpleDescentStatement.{u}) (rows : LocalRowComparisonStatement.{u,w})

include ss in
theorem sourceGrading : C.layers.SourceGrading := by
  have hg := (C.tower.withDegree.withWeyl C.ambient.coherent).sourceGeometry R.toDescentLaws
    (C.source.incidence ss C.ambient.coherent)
  exact C.grading.sourceGrading C.ambient.data.parameter R hg
    (C.grading.germs_of_patches C.ambient.data.parameter R C.ambient.coherent
      (C.source.patches ss C.extension)) C.lower

include rows in
theorem comparison (T) (h : (Z.diagram R.toDescentLaws).Transfers (Z.rows R.toDescentLaws) T) :
    ∃ U, C.layers.Comparison T U := by
  obtain ⟨U, hc, _⟩ := comparisonFromRows _ C.layers _ (Z.covers R.toDescentLaws)
    (rows R Z C.ambient.compat C.grading C.lower) T h
  exact ⟨U, hc⟩

include C ss rows in
theorem nonarchimedean :
    NonarchimedeanStatement (Z.diagram R.toDescentLaws) (Z.rows R.toDescentLaws) := by
  let E := C.ambient.data
  have hg := (C.tower.withDegree.withWeyl C.ambient.coherent).targetGeometry R.toDescentLaws
    (C.target.incidence ss C.ambient.coherent _)
  exact nonarchimedeanReduction _ _ C.layers (Z.covers _) E.top (Z.determination _)
    (C.comparison rows) (C.sourceGrading ss) (C.grading.targetLeading _ _ hg)
    C.pieces.1 C.pieces.2 (Z.inversion_of_blocks _ C.ambient.coherent R.conjugacy E.blocks)
    (E.chart.label R.toDescentLaws) (E.comparison C.ambient.coherent)

include ss rows in
theorem image : (Z.diagram R.toDescentLaws).Image C.transfer := by
  obtain ⟨T, _, ht, him⟩ := C.nonarchimedean ss rows
  rw [ht C.transfer (Z.transfers R.toDescentLaws C.ambient.data.top)]
  exact him

/-- Reconstruct a source class from the entire compatible family. -/
def equiv : (Z.diagram R.toDescentLaws).source.Q ≃ₗ[ℂ] (Z.diagram R.toDescentLaws).simultaneous :=
  (C.comparison rows C.transfer (Z.transfers _ C.ambient.data.top)).choose_spec.equiv
    (Z.covers _) (C.image ss rows)

include ss rows

theorem project (x : Z.X.tests.Q) :
    (Z.diagram R.toDescentLaws).projection (C.equiv ss rows x) = C.transfer x :=
  (C.comparison rows C.transfer (Z.transfers _ C.ambient.data.top)).choose_spec.top x

theorem inverse_levi (y : (Z.diagram R.toDescentLaws).simultaneous)
    (p : Z.Proper) (i : Z.Plus) (h : Z.label i = some p) :
    (Z.lower p i h).transfer R.toDescentLaws (C.lower p i h)
      ((Z.sourceLevi p).constant R.toDescentLaws ((C.equiv ss rows).symm y)) = y.val i :=
  (C.comparison rows C.transfer (Z.transfers _ C.ambient.data.top)).choose_spec.inverse_levi
    (Z.covers _) (C.image ss rows) y p i h

/-- The entire filtration is preserved for the fixed Lie dimension grading. -/
theorem below_iff (n : ℕ) (x : Z.X.tests.Q) :
    C.layers.targetBelow n (C.equiv ss rows x).val ↔ C.layers.sourceBelow n x :=
  (C.comparison rows C.transfer (Z.transfers _ C.ambient.data.top)).choose_spec.below_iff
    (C.sourceGrading ss) C.pieces.1 n x

theorem inverse_cuspidal (y : (Z.diagram R.toDescentLaws).simultaneous) :
    (C.equiv ss rows).symm y ∈ (Z.diagram R.toDescentLaws).cuspidal ↔
      ∀ p i, Z.label i = some p → y.val i = 0 := by
  refine Iff.trans ((C.comparison rows C.transfer
    (Z.transfers _ C.ambient.data.top)).choose_spec.inverse_cuspidal
    (Z.covers _) (C.image ss rows) (C.sourceGrading ss) C.pieces.1 y) ?_
  exact ⟨fun h p i hi => h p i hi (Nat.zero_le _), fun h p i hi _ => h p i hi⟩

end GeometricTransfer
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
