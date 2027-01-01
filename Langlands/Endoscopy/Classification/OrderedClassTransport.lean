import Langlands.Endoscopy.Classification.OrderedCommon
import Langlands.Endoscopy.SimultaneousTransfer.LeviForward

/-! # Rational transport of the ordered indices on a common row -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open SimultaneousTransfer HarmonicAnalysis LocalGroup Langlands.GroupScheme
open scoped PointInstances CategoryTheory.MonObj Classical
universe g z
attribute [local instance high] LocalGroup.conjugation

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I P N G A B : LocalGroup.{g}}
  {O : OrderedOrbits I P N} {R : OrderedOrbits G A B}

namespace LeviRows
variable (L : LeviRows.{g,g,z} F O) (m : Datum F)
  {central : m.S.CentralMeasures} {tori : m.S.TorusMeasures}
  (C : R.Classes (m.localMatching central tori)) (D : LeviCoordinates m.X.α L.entry.m.X.α)
  (W : AuxiliaryLevi m.E L.entry.m.E) (p : W.commonRows m.N L.entry.m.N)

/-- Rational conjugacies in the fixed class lists. The target equivalence acts
on the product index, so it records the correspondence even for repeated factors. -/
structure Transport where
  source : Fin ((L.common m W).source p).count ≃ Fin (R.source (C.row (L.upper m W p))).count
  target : Fin ((L.common m W).pos p).count × Fin ((L.common m W).neg p).count ≃
    Fin (R.pos (C.row (L.upper m W p))).count × Fin (R.neg (C.row (L.upper m W p))).count
  sourceConj : ∀ i, ∃ g : rationalPoints m.X.G, (rationalTwist m.X.α).conj g
    (D.chart.j (L.classes.source (L.lower m W p) i).val.val) =
      (C.source (L.upper m W p) (source i)).val.val
  targetConj : ∀ j, ∃ g : rationalPoints m.H, (rationalTwist (_root_.CategoryTheory.Iso.refl m.H)).conj g
    (W.up.chart.j (L.classes.target (L.lower m W p) j).val.val) =
      (C.target (L.upper m W p) (target j)).val.val

end LeviRows

/-- Rational class transport requires geometric compatibility of the norm maps,
independently of the coefficients or any choice of quotient volumes. -/
def ClassTransportStatement : Prop :=
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {I P N G A B : LocalGroup.{g}}
    {O : OrderedOrbits I P N} {R : OrderedOrbits G A B}
    (L : LeviRows.{g,g,z} F O) (m : Datum F)
    {central : m.S.CentralMeasures} {tori : m.S.TorusMeasures}
    (C : R.Classes (m.localMatching central tori)) (D : LeviCoordinates m.X.α L.entry.m.X.α)
    (W : AuxiliaryLevi m.E L.entry.m.E),
    LeviMatching.Forward D W.down m.N L.entry.m.N → L.entry.m.N.GaloisStable →
    ∀ p : W.commonRows m.N L.entry.m.N, Nonempty (L.Transport m C D W p)

end Langlands.Endoscopy.Classification.PacketTable.Orbital
