import Langlands.Endoscopy.Classical.SplitBCGenericActionReductionProof
import Langlands.Endoscopy.Tempered.ClassicalGenericActionProof

/-! # Generic action for split p-adic `Sp_{2n}` and `SO_{2n+1}`

Apply the split-group reduction to the general conditional comparison for the
generic constituent in AGIKMS §D.2.
-/

namespace Langlands.Endoscopy.SplitBC

universe u v w i g r o a j t m y l e d h b x s k

theorem genericAction :
    GenericActionStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k} :=
  genericActionReduction.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k}
    Tempered.classicalGenericAction.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k}

end Langlands.Endoscopy.SplitBC
