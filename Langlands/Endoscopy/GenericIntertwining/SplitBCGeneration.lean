import Langlands.Endoscopy.GenericIntertwining.CompactSpan
import Langlands.Endoscopy.GenericIntertwining.SplitBCOccurrencesProof

/-! # Block scalar generation for split symplectic and odd orthogonal Levis -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization.TorusGeneration

open ClassicalTits CentralBlocks GLBlocks BC.Intervals
open EvenOrthogonal (Cuts)
open SplitBC (Family blockPos middlePos)
open SplitBC.LeviBlocks
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints Classical
open private GLBlocks.entry GLBlocks.read_entry GLBlocks.at_block GLBlocks.at_middle from
  Langlands.Endoscopy.GenericIntertwining.SplitBCOccurrencesProof

universe u
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : Family) {n : ℕ} (c : Cuts n)

/-- The split cocharacter on one GL block and its contragredient partner. -/
def splitBCAxis (k : c.ends) : (BC.level b c).splitCenter :=
  ⟨block (BC.level b c) (slot c k ⟨0, c.width_pos k⟩), block_mem _ _⟩

theorem read_splitBC (k : c.ends) (π : F.Carrierˣ) :
    (BC.frame F b n).read ((leviEquiv (b := b) (F := F.Carrier) c
      (Pi.mulSingle k (GeneralLinear.scalar π), 1)).val) =
      torus (BC.kind b) F.Carrier (splitBCAxis b c k).val π := by
  let h := (BC.geometry F b n c).1
  let x := splitBCAxis b c k
  let m : leviM b c F.Carrier := Frame.eval h x π
  have hm : (BC.frame F b n).read m.val = torus (BC.kind b) F.Carrier x.val π := by
    simpa using (Frame.represents_eval h x).1 π
  let i := slot c k ⟨0, c.width_pos k⟩
  have hi : Inside c k i := slot_inside c k _
  have he (j l : SplitBC.Index b n) : m.val.val.val j l =
      if j = l then π.val ^ exponent (BC.kind b) (block (BC.level b c) i) (GLBlocks.entry b j) else 0 := by
    rw [← GLBlocks.read_entry F, hm, torus, Matrix.diagonal_apply]
    have e : GLBlocks.entry b j = GLBlocks.entry b l ↔ j = l := by cases b <;> rfl
    simp only [e, x, splitBCAxis, i]
  let E := leviEquiv (b := b) (F := F.Carrier) c
  have hs : E.symm m = (Pi.mulSingle k (GeneralLinear.scalar π), 1) := by
    apply Prod.ext
    · funext l
      apply Units.ext
      ext j t
      change m.val.val.val (blockPos b c l j) (blockPos b c l t) =
        ((Pi.mulSingle k (GeneralLinear.scalar π) : c.Blocks F.Carrier) l).val j t
      simp only [he, (blockPos_injective' (b := b) c l).eq_iff, GLBlocks.at_block b hi]
      by_cases hl : l = k
      · subst l
        simp [GeneralLinear.scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
      · simp [hl, Matrix.one_apply]
    · apply Subtype.ext
      apply Units.ext
      ext j t
      change m.val.val.val (middlePos b c j) (middlePos b c t) =
        (1 : SplitBC.Mat b (n - c.last) F.Carrier) j t
      simp only [he, (middlePos_injective (b := b) c).eq_iff, GLBlocks.at_middle b hi, zpow_zero,
        Matrix.one_apply]
  change (BC.frame F b n).read (E _).val = _
  rw [← hs, E.apply_symm_apply m]
  exact hm

theorem splitBC_of_residual (π : F.Carrierˣ) (hp : 0 < F.canonicalTopologicalData.ord π)
    (hr : compactSpan (SplitBC.points b (n - c.last) F.Carrier) = ⊤) :
    TorusGeneration (BC.frame F b n) (BC.level b c) (SplitBC.standardParabolic (b := b) F c).M π :=
  residual (r := c.width) F (leviEquiv (b := b) (F := F.Carrier) c) π hp
    (fun k => ⟨_, (splitBCAxis b c k).property, read_splitBC F b c k π⟩) hr

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization.TorusGeneration
