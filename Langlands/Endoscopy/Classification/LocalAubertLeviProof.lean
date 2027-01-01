import Langlands.Endoscopy.Classification.LocalAubertLevi
import Langlands.Endoscopy.Classification.LocalAubertXu

/-! # Proof of Xu's (A.1) in the principal case from its inputs -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Aubert Aubert.ActualCutComplex Aubert.Twisted Langlands.GeneralLinear BaseChange
open MeasureTheory HarmonicAnalysis TwistedAubert AubertFamily
universe u v w i g r o a b d z

/-- Xu's (A.1) in the principal case follows from its Levi inputs. -/
theorem principalXu : PrincipalXuStatement.{u,v,w,i,g,r,o,a,b,d,z} := by
  intro W _ _ K B p _ E D x s H Y J L hTI hI hD hJac hS hDual
  refine Transfers.principalAubert_of_expansion D x J Y.transport.inputTrace Y.cuts
    (Finset.univ : Finset {t : Cuts x.G.degree // reflect t = t})
    (fun t => (-1 : ℂ) ^ (t.val.filter fun j => j ≤ roots x.G.degree j).card)
    (fun t => Y.cutTerm t.val) ?_ L.target L.indJac (fun m => (-1 : ℂ) ^ L.rank m) ?_ hS hDual
  · intro f
    exact (Finset.sum_subtype (Finset.univ.filter fun t : Cuts x.G.degree => reflect t = t)
      (fun t => by simp) (fun t => (-1 : ℂ) ^ (t.filter fun j => j ≤ roots x.G.degree j).card *
        Y.cutTerm t f))
  · intro t _ v hv f h hm
    rw [hTI t f, hJac t v hv (L.twistedConstant t f) (fun w => L.constant (L.target t w) h)
      (fun w => hD t f h hm w)]
    exact Finset.sum_congr rfl fun w _ => (hI _ v h).symm

end Langlands.Endoscopy.Classification.PacketTable
