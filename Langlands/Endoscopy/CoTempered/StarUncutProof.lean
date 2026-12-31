import Langlands.Endoscopy.CoTempered.StarUncut
import Langlands.Endoscopy.CoTempered.StarBoundedProof

/-! # Removing occurrence bounds from the selected diagram -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification StarBounded
universe u t v k i g r o a


set_option maxHeartbeats 2600000 in
theorem starUncut : StarUncutStatement.{u,t,v,k,i,g,r,o,a} := by
  intro V _ _ L N K x hx h q one C real d
  let B := L.table K
  let p := (presentation B N x).symm q
  obtain ⟨b,X,T,M,A,test⟩ := h p one (restrictCounts p hx C)
    (restrictRealizes p hx (L.ops K) C real) ⟨d,residual_le p hx⟩
  obtain ⟨f,amb,ind,res,tempered,nτ,φτ,su,eτ,ds,de,I,std,incl,inj,retr,head⟩ := X
  obtain ⟨one',j,τ,same,temp,xa,xi,xr,ha,hi,hr,hg,base,ext,field,field₀,fieldτ,
    degree₀,degreeτ,ldim,adim,gl,inducingParam,residualParam,oddGood,oddOther⟩ := T
  change amb = _ at ha
  change ind = _ at hi
  change res = _ at hr
  subst amb ind res
  let Y : StarData.{u,g,r,i,o} :=
    ⟨f,StarMember.ofKey B x xa.val,StarMember.ofKey B q.residual xi.val,
      StarMember.ofKey B τ xr.val,tempered,nτ,φτ,su,eτ,ds,de,I,std,incl,inj,retr,head⟩
  let S : StarKeyData Y B q :=
    ⟨one',j,τ,same,temp,xa.val,xi.val,xr.val,rfl,rfl,rfl,hg,base,ext,field,field₀,fieldτ,
      degree₀,degreeτ,ldim,adim,gl,inducingParam,residualParam,oddGood,oddOther⟩
  let U : StarMaps Y := ⟨M.P₂,M.into,M.injective,M.top,M.vertical,M.paired⟩
  refine ⟨b,Y,S,U,?_,?_⟩
  · exact ⟨congrArg Subtype.val A.inducing,congrArg Subtype.val A.ambient,
      A.smooth,A.induction,A.paired⟩
  · obtain ⟨⟨range,top⟩,eqn,paths⟩ := test
    refine ⟨⟨range,?_⟩,?_,paths⟩
    · cases eτ <;> exact top
    · cases su <;> cases eτ <;> exact eqn

end Langlands.Endoscopy.CoTempered
