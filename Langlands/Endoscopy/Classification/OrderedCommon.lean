import Langlands.Endoscopy.Classification.AubertMeasuredLevis

/-! # Restriction of a measured ordered Levi to common regular rows -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open SimultaneousTransfer HarmonicAnalysis LocalGroup
open scoped PointInstances CategoryTheory.MonObj Classical
universe g z

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I P N : LocalGroup.{g}} {O : OrderedOrbits I P N}

namespace LeviRows
variable (L : LeviRows.{g,g,z} F O) (m : Datum F) (W : AuxiliaryLevi m.E L.entry.m.E)

/-- Forget only the ambient regularity condition. -/
def lower (p : W.commonRows m.N L.entry.m.N) : L.entry.m.N.rows L.entry.m.E :=
  ⟨p.val, p.property.1⟩

/-- The fixed ambient parameter is determined by the auxiliary Levi map. -/
def upper (p : W.commonRows m.N L.entry.m.N) : m.N.rows m.E :=
  ⟨W.up.ambient ⟨p.val, p.property.2.choose⟩, p.property.2.choose_spec⟩

/-- Keep all three measured lists at each retained parameter. Several
parameters may refer to the same list. -/
def common : OrderedOrbits I P N where
  Regular := ↥(W.commonRows m.N L.entry.m.N)
  source p := O.source (L.classes.row (L.lower m W p))
  pos p := O.pos (L.classes.row (L.lower m W p))
  neg p := O.neg (L.classes.row (L.lower m W p))

end LeviRows

/-- All full matching equations are detected on the common regular set.
The target test is arbitrary on the whole ordered product. -/
def CommonMatchesStatement : Prop :=
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I P N : LocalGroup.{g}}
    {O : OrderedOrbits I P N} (L : LeviRows.{g,g,z} F O) (m : Datum F)
    (W : AuxiliaryLevi m.E L.entry.m.E) (f : SchwartzBruhat I.X)
    (k : SchwartzBruhat (P.X × N.X)), (L.common m W).Matches f k ↔ O.Matches f k

end Langlands.Endoscopy.Classification.PacketTable.Orbital
