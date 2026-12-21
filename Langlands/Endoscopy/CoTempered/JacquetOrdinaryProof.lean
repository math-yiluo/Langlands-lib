import Langlands.Endoscopy.CoTempered.JacquetOrdinary

/-! # Ordinary block sum for the two Jacquet steps -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure JacquetSegments JacquetOrdinary
open scoped Classical
universe u g r i o w t v k a l

set_option maxHeartbeats 600000 in
theorem jacquetOrdinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro direct V _ _ K B J Λ S R W ok c
  constructor
  · intro y q A cat d Q sub weil tail
    have common : ∀ j ∈ Q.m₀, Q.segment j = c.mark.ordinary.segment j := by
      intro j hj
      apply Subtype.ext
      apply MonoidHom.ext
      rintro ⟨w,z⟩
      apply Units.ext
      apply Matrix.ext
      intro a b
      let e : Fin (S.deg j.ρ) × Fin j.len ≃ Fin ((S.deg j.ρ).val * j.len.val) := finProdFinEquiv
      obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective a
      obtain ⟨⟨k,t⟩,rfl⟩ := e.surjective b
      have h := Q.formula j hj w z i k r t
      have he := congrArg (fun f => (f w).val i k) (weil j hj)
      exact h.trans ((congrArg (fun u => ((artinNorm c.X.D.factors.F c.X.D.factors.E).half w : ℂ) ^ j.mid *
        u * GlobalGL.arthurEntry j.len z r t) he).trans
          (c.mark.ordinary.formula j (Multiset.mem_of_le sub hj) w z i k r t).symm)
    refine ⟨⟨_,Q.φ⟩,tail,?_⟩
    have he : Q.m₀.map (fun j => (⟨_,Q.segment j⟩ : Piece c.X.D.factors.F c.X.D.factors.E)) =
        Q.m₀.map (piece c) := by
      apply Multiset.map_congr rfl
      intro j hj
      rw [common j hj]
    rw [← he]
    exact Q.decomposes
  · intro δ b d k s m n φ r ρ _ _ changeM retained blocks
    obtain ⟨x,hx,hφ⟩ := retained
    obtain ⟨n',Q,hQ⟩ := exists_realizes direct
      (paired c.X.D.factors.lift ((removed δ d k s).map (piece c)))
    have parts : c.mark.hnt.m₀.map (piece c) =
        m.map (piece c) + (removed δ d k s).map (piece c) := by
      rw [changeM,Multiset.map_add]
    refine ⟨n',Q,Realizes.isBlockSum hx parts c.mark.ordinary.decomposes hφ hQ,?_⟩
    rw [← labels δ b d k s]
    exact (realizes_paired_iff_initialFamilyShape Q ρ _ (piece c) (label b) (reflected b)
      (fun j h => (blocks j h).1) (fun j h => (blocks j h).2)).mp hQ

end Langlands.Endoscopy.CoTempered
