import Langlands.Endoscopy.Classification.OrderedCoefficients
import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates

/-! # A single normalization for a full ordered Levi chart -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme SimultaneousTransfer LocalGroup
open scoped PointInstances
universe b g z
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace Datum
variable (m n : Datum F)

/-- All matches under the two inclusions, allowing an arbitrary rational
source representative and an arbitrary representative of the stable target. -/
def Along (L : LeviCoordinates m.X.α n.X.α)
    (H : LeviCoordinates (Iso.refl m.H) (Iso.refl n.H))
    (x : n.N.Pairs n.E) (y : m.N.Pairs m.E) : Prop :=
  (∃ g, (rationalTwist m.X.α).conj g (L.chart.j x.val.2) = y.val.2) ∧
    geometricConjugate (Iso.refl m.H) (H.chart.j x.val.1.val) y.val.1.val

/-- Select one absolute ratio over the whole relation, before choosing any
row or any central power. Leave the normalization alone on an empty locus. -/
def calibration (R : n.N.Pairs n.E → m.N.Pairs m.E → Prop) : ℂˣ :=
  if h : ∃ x y, R x y then m.reduced h.choose_spec.choose / n.reduced h.choose else 1

end Datum

namespace Ordered
variable [CharZero F] {L P N : LocalGroup.{g}} (D : Ordered F L P N) (m : Datum F)
  (R : D.m.N.Pairs D.m.E → m.N.Pairs m.E → Prop)

/-- Set the absolute factor before assigning the weights of the Levi classes.
Both point maps and the Haar identifications are unchanged. -/
def aligned : Ordered F L P N where
  m := D.m.adjust (m.calibration D.m R)
  rep := D.rep
  point := D.point
  twist := D.twist
  sourceMeasure := D.sourceMeasure
  product := D.product
  targetMeasure := D.targetMeasure

/-- Use the classes of the aligned entry directly, with its local solutions. -/
def leviRows {O : OrderedOrbits L P N} (c : D.m.S.CentralMeasures) (r : D.m.S.TorusMeasures)
    (C : O.Classes ((D.aligned m R).m.localMatching c r))
    (s : C.SourceOrbits (fun z => (D.point z).val * D.rep)) (t : C.ProductTarget D.pairPoint)
    (v : LocalMatching.LocalSolutions.{b,z} ((D.aligned m R).m.localMatching c r)) :
    LeviRows.{g,b,z} F O := ⟨D.aligned m R,c,r,C,s,t,v⟩

/-- Agreement on the whole relation and uniqueness when nonempty. The
rescaling also transports local solvability for the measured chart. -/
def OrderedCalibrationStatement : Prop :=
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {L P N : LocalGroup.{g}}
    (D : Ordered F L P N) (m : Datum F) (R : D.m.N.Pairs D.m.E → m.N.Pairs m.E → Prop),
    let n := D.m
    let d := D.aligned m R
    let a := m.calibration n R
    (∀ x y, R x y → Bifactor.RootRestriction (n.A.relative.roots x) (m.A.relative.roots y)) →
    (∀ x y, R x y → ∀ x' y', R x' y' → Bifactor.PairingRestriction
      (n.A.relative.cycles x x') (m.A.relative.cycles y y')) →
    (∀ x y, R x y → d.m.reduced x = m.reduced y ∧ a = m.reduced y / n.reduced x) ∧
    ((¬ ∃ x y, R x y) → a = 1) ∧
    (∀ f k, d.Matches f k ↔ D.Matches f ((a : ℂ)⁻¹ • k)) ∧
    ∀ (c : n.S.CentralMeasures) (r : n.S.TorusMeasures),
      LocalMatching.LocalSolutions.{b,z} (n.localMatching c r) →
      Nonempty (LocalMatching.LocalSolutions.{b,z} (d.m.localMatching c r))

end Ordered
end Langlands.Endoscopy.Classification.PacketTable.Orbital
