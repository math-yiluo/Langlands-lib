import Langlands.Endoscopy.Classical.TitsSplitBCActionEntries
import Langlands.Endoscopy.Classical.TitsBlocksProof
import Langlands.Endoscopy.Classical.TitsSplitBCGeometryProof

/-! # From split Levi transport to the signed block action -/

namespace Langlands.Endoscopy.ClassicalTits.BC

open GenericIntertwining SplitBC Tempered
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u

/-- Use the absolute representative given by relative transport and read its
conjugation on the blocks. -/
theorem actionStatement : ActionStatement.{u} := by
  intro p _ F b n c
  have lift (d : Cuts n) (B : BlockMap c d) (a : Signed n) (ha : Corresponds B a) :
      ∃ w : Lift (standardParabolic (b := b) F c) (standardParabolic F d),
        (frame F b n).read w.rep = matrix (kind b) F.Carrier a ∧ Acts F b B ha.1 w := by
    have hf : (level b c).FullRelative (level b d) a :=
      ⟨(rangeStatement b n c d).2.2 B a ha, rfl, by simp [level]⟩
    have hal : (frame F b n).Allows a := by intro h; cases b <;> cases h
    have tr := (geometry F b n c).2.2 d
    have he := Frame.read_lift tr a hal hf
    exact ⟨_, he, acts_of_read ha _ he⟩
  refine ⟨lift, ?_⟩
  intro D
  obtain ⟨a, ha, _⟩ := (rangeStatement b n c c).2.1 (BlockMap.ofSelf D)
  obtain ⟨w, hw, hact⟩ := lift c _ a ha
  exact ⟨a, w, ha, (rangeStatement b n c c).2.2 _ a ha, hw, hact⟩

end Langlands.Endoscopy.ClassicalTits.BC
