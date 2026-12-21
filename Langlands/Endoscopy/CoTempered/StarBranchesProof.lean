import Langlands.Endoscopy.CoTempered.StarBranches

/-! # Computing the initial scalar on the chosen Jacquet row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q

set_option maxHeartbeats 2000000 in
theorem starBranches : StarBranchesStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q} := by
  intro steps initial shape direct rules lem V _ _ L G U assigned hp Λ S W _ dom li co rows
  apply steps rules lem L G U assigned hp S W (starScope L G dom)
  intro c
  have hx : InRange G c.key := c.inRange.1
  have hb : c.key.G.degree ≤ G.degree :=
    hx.1.elim (fun h => le_of_eq (congrArg Index.degree h)) Nat.le_of_lt
  have hc := co c.key hx c.pres
  obtain ⟨R⟩ := rows c ((residualBound c.pres).trans hb) hc
  -- The bounds in the row fields differ only by proofs of the same inequality.
  refine ⟨⟨R.P, R.T, R.previous, hx.1, hc, li c.pres.residual, fun _ => R.exchange, R.basis,
    R.fixed, fun _ => R.middle, ?_⟩⟩
  intro _ D hi hr hj hk hg hπ
  have X := R.lifts D hi hr hj hk hg hπ
  refine ⟨?_, X.first, X.even, X.odd, X.mixed⟩
  intro almost
  obtain ⟨H, ⟨O⟩, same⟩ := X.initial almost
  exact initial shape direct lem.spectrum c R.P R.T D (L.presents _ c.pres.residual)
    R.previous H O same almost

end Langlands.Endoscopy.CoTempered
