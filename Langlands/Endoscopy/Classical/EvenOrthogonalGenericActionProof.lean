import Langlands.Endoscopy.Classical.EvenOrthogonalGenericActionReductionProof
import Langlands.Endoscopy.Tempered.ClassicalGenericActionProof

/-! # The generic-action comparison for quasi-split p-adic `SO_{2m+2}`

The reduction `genericActionReduction` specializes `Tempered.classicalGenericAction`
to the standard parabolic subgroups and Jacquet cells of the matrix model.
-/

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

universe u v w i g r o a j t m y l e d h b x s k

theorem genericAction :
    GenericActionStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k} :=
  genericActionReduction.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k}
    Tempered.classicalGenericAction.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k}

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
