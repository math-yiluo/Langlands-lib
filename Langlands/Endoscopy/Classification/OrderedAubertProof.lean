import Langlands.Endoscopy.Classification.OrderedAubert
import Langlands.Endoscopy.Classification.LeviCharacterProof
import Langlands.Endoscopy.Classification.LeviExpansionProof
import Langlands.Endoscopy.Classification.LeviSubdivisionProof
import Langlands.Endoscopy.Classification.OrderedJacquetProof
import Langlands.Endoscopy.Classification.OrderedLeviProof

/-! # Ordered transfer of the signed Jacquet expansion -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis PacketTable PacketTable.Transfers
open scoped Classical
universe u v w i g r o a l

namespace PacketTable.Transfers.OrderedCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s)

private theorem signed_expansion (hs : Y.rows.Weighted) (hJ : Y.Jacquet)
    (hI : Y.Induction) (hP : Y.PreservesSupport)
    (v vp vn) (h : D.SpectralPair x s v vp vn)
    (f) (hf : B.S.Support (B.P x) s f) (t) (ht : (D.E x s).Matches f t) :
    Y.ambient.expansion v f = Y.pos.expansion vp (left t) * Y.neg.expansion vn (right t) := by
  let b : Y.Q × Y.R → ℂ := fun j => Y.jacquetPair j vp vn (Y.constants j t)
  calc
    _ = ∑ p, (-1 : ℂ) ^ Y.rows.ambient p * ∑ z, b (Y.rows.target p z) := by
      apply Finset.sum_congr rfl
      intro p _
      obtain ⟨U, hU, hsum⟩ := hJ v vp vn h p
      rw [Y.ambientRank, hsum _ (hP p f hf)]
      congr 1
      exact Finset.sum_congr rfl fun z _ => hI p z _ _ (hU z) f hf t ht
    _ = ∑ j, (-1 : ℂ) ^ Y.rows.endoscopic j * b j := hs b
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold LocalGroup.Cuts.expansion
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Y.endoscopicRank, pow_add, b, jacquetPair, constants,
        Distribution.tensor_apply_tensor]
      exact mul_mul_mul_comm _ _ _ _

private theorem support_zero (x : Key K) (t : B.S.ConnectedTest (B.P x).group) :
    B.S.Support (B.P x) 0 t.val :=
  fun _ => ⟨fun _ => t.property, fun h => (h (B.P x).family.plus.zero_mem).elim⟩

/-- At one representative the comparison uses only the three component models,
the Weyl count and the transfer inputs on the given cuts. -/
theorem endoscopicAubert {M : B.Models} {J : B.Duality}
    (e : J = B.duality M) (inputs : Y.Inputs M) : D.EndoscopicAubert x J s := by
  intro v vp vn hpair f hf t ht
  obtain ⟨ha, hp, hn, hs, hr, hc, hd, hm, hl⟩ := inputs
  have exp := componentExpansion LocalGroup.inductionCharacter M J e
  rw [exp x s _ ha v f hf,
    exp _ 0 _ hp vp _ (support_zero _ ((D.choice x s).pos.atKey rfl t.1)),
    exp _ 0 _ hn vn _ (support_zero _ ((D.choice x s).neg.atKey rfl t.2))]
  exact Y.signed_expansion ((LeviSubdivision.leviSign Y.rows).2.mp hs)
    (orderedJacquet Y hr hm hl) (orderedInduction Y hr hc hd) hc v vp vn hpair f hf t ht

end PacketTable.Transfers.OrderedCuts

/-- For an Aubert family identified with the model duality, apply the signed
comparison at each representative with its own ordered cuts. -/
theorem orderedAubert : OrderedAubertStatement.{u,v,w,i,g,r,o,a,l} := by
  intro W _ _ L K n U x _ _ M e h s
  obtain ⟨Y, inputs⟩ := h s
  exact Y.endoscopicAubert e inputs

end Langlands.Endoscopy.Classification
