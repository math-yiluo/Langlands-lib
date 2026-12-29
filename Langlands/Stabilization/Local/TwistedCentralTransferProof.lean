import Langlands.Stabilization.Local.TwistedCentralTransfer
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Matching and independence of upper representatives -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open Endoscopy Endoscopy.SimultaneousTransfer

universe w

set_option maxHeartbeats 500000 in
theorem twistedCentralTransfer : TwistedCentralTransferStatement.{w} := by
  intro F _ _ _ _ _ Y Z N _ _ B D S H A g e R
  have lift (f : (auxOrdinary (B.V g)).Test) :
      ∃ (v : (B.W g).space.tests.Test) (u : e.Y.tests.Test),
        A.proj g v = f ∧ e.Y.tests.classOf u = e.transfer ((B.W g).space.tests.classOf v) := by
    obtain ⟨v, hv⟩ := (A.relations g).1 f
    obtain ⟨u, hu⟩ := e.Y.tests.kernel.mkQ_surjective (e.transfer ((B.W g).space.tests.classOf v))
    exact ⟨v, u, hv, hu⟩
  have hm : R.rows.ExistsMatches := by
    intro f
    obtain ⟨v, u, rfl, hu⟩ := lift f
    exact ⟨R.target.avg u, R.compatibility v u hu⟩
  refine ⟨hm, transferDescent _ _ _ hm R.separates, ?_⟩
  intro T
  constructor
  · intro ht v u hu
    apply R.separates.eq_of_eval_eq
    intro j
    exact (ht (A.proj g v) j).trans (R.compatibility v u hu j).symm
  · intro ht f j
    obtain ⟨v, u, rfl, hu⟩ := lift f
    exact (congrArg (Z.tests.eval j.val) (ht v u hu)).trans (R.compatibility v u hu j)

end Langlands.Stabilization.Local.Twisted
