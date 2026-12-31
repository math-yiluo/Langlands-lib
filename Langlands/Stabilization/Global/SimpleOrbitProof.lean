import Langlands.Stabilization.Global.SimpleOrbit
import Langlands.Endoscopy.Classical.TitsSplitBCActionProof
import Langlands.Endoscopy.Classical.TitsUnitaryActionProof
import Langlands.Endoscopy.Classical.TitsUnitaryRangeProof
import Langlands.Endoscopy.Classical.TitsEvenActionProof

/-! # Signed block translates on ambient conjugacy classes -/

noncomputable section
set_option autoImplicit false
open Langlands Langlands.Endoscopy Langlands.Endoscopy.ClassicalTits
open Langlands.Endoscopy.Tempered
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

namespace Langlands.Stabilization.Global
universe u v

/-- Lift each signed block map to a conjugating element, allowing the full
orthogonal group on type D charts. -/
theorem simpleOrbit : SimpleOrbitStatement.{u,v} := by
  intro p _ F
  refine ⟨?_, ?_, ?_⟩
  · intro k n c d B
    obtain ⟨a, ha, _⟩ := (BC.rangeStatement k n c d).2.1 B
    obtain ⟨w, _, hw⟩ := (BC.actionStatement F k n c).1 d B a ha
    refine ⟨ha.1, fun x y => isConj_iff.mpr ⟨w.rep, ?_⟩⟩
    exact congrArg Subtype.val (hw x y)
  · intro E _ _ b n
    obtain ⟨φ, hφ, lift⟩ := Unitary.action F E b n
    refine ⟨φ, hφ, ?_⟩
    intro c d B
    obtain ⟨a, ha, _⟩ := (Unitary.rangeStatement b n c d).2.1 B
    obtain ⟨h, w, _, hw⟩ := lift c d B a ha
    exact ⟨h, fun x y => isConj_iff.mpr ⟨w.rep, hw x y⟩⟩
  · intro m δ
    constructor
    · intro K _ _ _ r hr s t hs ht es hes et het B z
      obtain ⟨a, ha, _⟩ := (BC.rangeStatement .sp _ s.cuts.widen t.cuts.widen).2.1
        (Even.Chart.widen B)
      have h := Even.Chart.corresponds_of_bc (z := z) ha (fun _ => by
        change s.cuts.last < m + 1
        exact Nat.lt_succ_of_le (SplitBC.last_le s.cuts))
      obtain ⟨g, _, _, hg⟩ := (Even.actionStatement F m δ K r hr).1 s t hs ht es hes et het B z _ h
      exact ⟨h.1, fun x y => ⟨g, hg x y⟩⟩
    · intro c d w w' es hes et het B x
      have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
      obtain ⟨o, ho⟩ : ∃ o : ZMod 2, w'.val = if o = 0 then w.val else -w.val := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (w'.property.trans w.property.symm) with e | e
        · exact ⟨0, by simpa using e⟩
        · exact ⟨1, by simpa using e⟩
      obtain ⟨a, ha, _⟩ := (BC.rangeStatement .sp _ c.finish d.finish).2.1 B
      have h := Even.Chart.corresponds_of_bc (z := 0) ha (fun ne => (ne rfl).elim)
      obtain ⟨g, _, _, hg⟩ := (Even.actionStatement F m δ F.Carrier w.val w.property).2.1
        c d w w' o rfl ho es hes et het B _ h
      exact ⟨g, hg x⟩

end Langlands.Stabilization.Global
