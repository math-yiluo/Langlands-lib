import Langlands.Endoscopy.Tempered.SplitTraceStatement
import Langlands.Endoscopy.Tempered.EvenPowerFrameStatement
import Langlands.Endoscopy.Tempered.UnitaryPowerSlicesStatement

/-! # The spectral information in the classical slice invariants -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix TraceCartan

set_option maxHeartbeats 1600000 in
/-- Traces in types B and C and twisted half-traces in unitary type
determine the characteristic polynomial. Type D retains the signed
paired sum as well. -/
def ClassicalCharpolyStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F],
    (∀ (b : SplitBC.Family) (n : ℕ) (x y : SplitBC.lieSpace b n F),
      (fun j : Fin n => trace (x.val ^ (2*j.val + 2))) =
        (fun j : Fin n => trace (y.val ^ (2*j.val + 2))) ↔
        x.val.charpoly = y.val.charpoly) ∧
    (∀ (m : ℕ) (d : Fˣ) (x y : EvenOrthogonal.lieSpace m d),
      EvenOrthogonal.evenInvariant x = EvenOrthogonal.evenInvariant y ↔
        x.val.charpoly = y.val.charpoly ∧
        pfaffianSum (EvenOrthogonal.evenPairs m) (EvenOrthogonal.gram m d * x.val) =
          pfaffianSum (EvenOrthogonal.evenPairs m) (EvenOrthogonal.gram m d * y.val)) ∧
    ∀ (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) (x y : UnitaryRegular.lieSpace a n),
      (fun j : Fin n => (2 : F)⁻¹ * Algebra.trace F (Extension a)
        (trace (UnitaryRegular.unitaryPowerWeight a j.val • x.val ^ (j.val + 1)))) =
      (fun j : Fin n => (2 : F)⁻¹ * Algebra.trace F (Extension a)
        (trace (UnitaryRegular.unitaryPowerWeight a j.val • y.val ^ (j.val + 1)))) ↔
        x.val.charpoly = y.val.charpoly

end Langlands.Endoscopy.Tempered
