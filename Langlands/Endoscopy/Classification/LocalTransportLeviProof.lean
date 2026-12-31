import Langlands.Endoscopy.Classification.LocalTransportLevi
import Langlands.Endoscopy.Classification.LeviSubdivisionProof

/-! # Xu's principal transfer identity for a transported GL input -/

namespace Langlands.Endoscopy.Classification.PacketTable
open Aubert Aubert.ActualCutComplex Aubert.Twisted TwistedAubert
universe u v w i g r o a b d z

/-- Xu's (A.1) on principal matching tests, with an arbitrary source key. -/
theorem transportXu : TransportXuStatement.{u,v,w,i,g,r,o,a,b,d,z} := by
  intro W _ _ K B p _ E D y x H Y J L hTI hI hD hJac hS hDual v hv f h hm
  let R : LeviSubdivision.Rows {t : Cuts x.G.degree // reflect t = t} L.Std :=
    { Weyl := L.Weyl
      finite := L.weylFinite
      target := L.target
      ambient := fun t => (t.val.filter fun j => j ≤ roots x.G.degree j).card
      endoscopic := L.rank }
  have signs : R.Signs := by
    intro m
    refine Eq.trans ?_ (hS m)
    refine Finset.sum_congr rfl fun t _ => ?_
    -- The two filters decide equality of standard parabolics using different instances.
    congr 4
  let b : L.Std → ℂ := fun m => B.S.realize _ (L.indJac m v) h.val
  calc
    Y.cuts f = ∑ t, (-1 : ℂ) ^ R.ambient t * Y.cutTerm t.val f :=
      Finset.sum_subtype (Finset.univ.filter fun t : Cuts x.G.degree => reflect t = t)
        (fun t => by simp) (fun t => (-1 : ℂ) ^ (t.filter fun j => j ≤ roots x.G.degree j).card *
          Y.cutTerm t f)
    _ = ∑ t, (-1 : ℂ) ^ R.ambient t * ∑ w, b (L.target t w) := by
      refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) ?_
      rw [hTI t f, hJac t v hv (L.twistedConstant t f) (fun w => L.constant (L.target t w) h)
        (hD t f h hm)]
      exact Finset.sum_congr rfl fun w _ => (hI _ v h).symm
    _ = ∑ m, (-1 : ℂ) ^ L.rank m * b m := R.signs_iff_weighted.mp signs b
    _ = J.realize (B.P x) 0 v h.val := (hDual v h).symm

end Langlands.Endoscopy.Classification.PacketTable
