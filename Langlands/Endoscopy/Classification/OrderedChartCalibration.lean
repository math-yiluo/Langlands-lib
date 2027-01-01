import Langlands.Endoscopy.Classification.OrderedRowComparison
import Langlands.Endoscopy.Classification.LocalReferenceRow

/-! # Calibrating the measured Levi chart before restriction -/
noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital.LeviRows
open Langlands.GroupScheme SimultaneousTransfer LocalGroup HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] LocalGroup.conjugation
universe g z
variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I P N : LocalGroup.{g}}
  {O : OrderedOrbits I P N} (L : LeviRows.{g,g,z} F O) (m : Datum F)
  (D : LeviCoordinates m.X.α L.entry.m.X.α) (W : AuxiliaryLevi m.E L.entry.m.E)

/-- One unit on the entire relation of the two inclusions. -/
def chartUnit : ℂˣ := m.calibration L.entry.m (m.Along L.entry.m D W.up)

/-- Only the source weights change. -/
def calibrated : OrderedOrbits I P N :=
  { O with source := fun r => I.scaleOrbits (L.chartUnit m D W : ℂ) (O.source r) }

/-- The rational lifts, both enumerations and the original class scales. -/
def calibratedClasses : (L.calibrated m D W).Classes
    ((L.entry.m.adjust (L.chartUnit m D W)).localMatching L.central L.tori) :=
  ⟨L.classes.row,L.classes.covers,L.classes.scale,L.classes.source,L.classes.target⟩

/-- The two fields to transport when changing the absolute Levi normalization. -/
structure Preparation where
  source : (L.calibratedClasses m D W).SourceOrbits (fun x => (L.entry.point x).val * L.entry.rep)
  solutions : LocalMatching.LocalSolutions.{g,z}
    ((L.entry.m.adjust (L.chartUnit m D W)).localMatching L.central L.tori)

/-- The full input to the measured Levi construction, before taking common rows. -/
def prepared (h : L.Preparation m D W) : LeviRows.{g,g,z} F (L.calibrated m D W) :=
  L.entry.leviRows m (m.Along L.entry.m D W.up) L.central L.tori
    (L.calibratedClasses m D W) h.source L.target h.solutions

/-- Pinning on the full relation gives a single chart for the full and
common matching equations. -/
def OrderedChartCalibrationStatement : Prop :=
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I P N : LocalGroup.{g}}
    {O : OrderedOrbits I P N} (L : LeviRows.{g,g,z} F O) (m : Datum F)
    (D : LeviCoordinates m.X.α L.entry.m.X.α) (W : AuxiliaryLevi m.E L.entry.m.E),
    m.Pinned L.entry.m (m.Along L.entry.m D W.up) →
    ∃ h : L.Preparation m D W,
      let J := L.prepared m D W h
      let a := (L.chartUnit m D W : ℂ)
      m.Based J.entry.m (m.Along J.entry.m D W.up) ∧
      (∀ f k, J.entry.Matches f k ↔ L.entry.Matches f (a⁻¹ • k)) ∧
      (∀ f k, (L.calibrated m D W).Matches f k ↔ O.Matches f (a⁻¹ • k)) ∧
      ∀ f k, (J.common m W).Matches f k ↔ (L.common m W).Matches f (a⁻¹ • k)

end Langlands.Endoscopy.Classification.PacketTable.Orbital.LeviRows
