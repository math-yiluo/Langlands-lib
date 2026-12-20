import Langlands.Endoscopy.Classical.EvenOrthogonalGenericActionStatement

/-! # Reduction of the generic-action comparison for quasi-split `SO_{2m+2}`

The general comparison `Tempered.ClassicalGenericActionStatement` implies its specialization
`EvenOrthogonal.MatrixModel.GenericActionStatement` to the standard parabolic subgroups, Jacquet
cells and Whittaker data of the matrix model of quasi-split `SO_{2m+2}` over a p-adic field.
-/

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

universe u v w i g r o a j t m y l e d h b x s k

/-- `Tempered.ClassicalGenericActionStatement` implies
`EvenOrthogonal.MatrixModel.GenericActionStatement` at the same universe levels. -/
def GenericActionReductionStatement : Prop :=
  Tempered.ClassicalGenericActionStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k} →
    GenericActionStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k}

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
