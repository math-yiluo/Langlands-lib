import Langlands.Endoscopy.CoTempered.StarChosenSteps
import Mathlib.Logic.Equiv.Fintype

/-! # Using the chosen comparison throughout the four branches -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q

set_option maxHeartbeats 3500000 in
/-- Each case is first replaced by one with a surjective Weil labeling and
the same scalar data; one chosen row for that case then supplies the
comparison for all four branches of `StarPacketSteps`. -/
theorem starChosenSteps :
    StarChosenStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q} := by
  intro initial shape direct rules lem V _ _ L G hp Λ S A W dec labels rows
  let Case := StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
    (starScope L G (A.domain (L.ops G.extension)))
  have complete (c : Case) :
      ∃ R : StarCaseRealization c.X c.T, Function.Surjective R.basis := by
    have names : Nonempty (W ≃ (c.X.D.factors.place c.T.base).Label) := by
      rw [c.inRange.2.1.1]
      exact labels
    obtain ⟨a⟩ := names
    let F := insert c.X.block (Finset.univ.image c.blocks.label)
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun j : F => a j)
      (fun j : F => c.blocks.basis j) (a.injective.comp Subtype.val_injective)
      (c.blocks.basis.injective.comp Subtype.val_injective)
    let b := a.trans σ
    have gl : b c.X.block = c.blocks.basis c.X.block := hσ ⟨_, by simp [F]⟩
    have kept (j) : b (c.blocks.label j) = c.blocks.basis (c.blocks.label j) :=
      hσ ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
    exact ⟨{ c.blocks with
      basis := b.toEmbedding
      gl := c.blocks.gl.trans (congrArg (fun v => ({v} : Multiset _)) gl.symm)
      weil := fun j => (kept j).trans (c.blocks.weil j) },b.surjective⟩
  choose R surj using complete
  let full (c : Case) : Case := { c with blocks := R c }
  let row (c : Case) := Classical.choice (rows (full c) (surj c))
  refine ⟨⟨fun c => (row c).P, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c almost
    obtain ⟨H,⟨O⟩,same⟩ := (row c).inputs.initial almost
    exact initial shape direct lem.spectrum (full c) (row c).P (row c).T (row c).D
      (L.presents _ _) (row c).previous H O same almost
  · intro c hn
    let T := (row c).T
    exact ⟨T.system,(row c).D.occ,rules.criterion T.spectrum
      (fun σ b d _ _ => TableOcc.gen_sq T.L σ b d) T.top,
      (row c).inputs.first hn,(row c).D.values c.lengthParity⟩
  · intro c hn C hc
    exact lem.packetA rules.criterion rules.ascend lem.stepA lem.caseC.initial lem.caseC.raw
      lem.caseC.zeta lem.expansion lem.tensor lem.spectrum lem.block lem.segment
      (full c) C hc (row c).T (row c).D ((row c).inputs.even hn C hc)
  · intro c hn C hc
    exact lem.packetB rules.criterion rules.odd lem.stepB lem.sum (full c) C hc
      (row c).T (row c).D (row c).previous ((row c).inputs.odd hn C hc)
  · intro c hn C hc
    have packet : L.PacketInput c.key.G := by
      rcases c.inRange.1.1 with h | h
      · rw [h]
        exact hp
      · exact ⟨fun ψ _ => hp.2 _ h ψ,fun H lt => hp.2 H (lt.trans h)⟩
    obtain ⟨Y⟩ := (row c).inputs.mixed hn C hc
    exact (lem.packetC lem.caseC L (full c) C hc packet Y).2

end Langlands.Endoscopy.CoTempered
