import Langlands.Endoscopy.Classical.SplitBCGenericActionStatement

/-! # Reduction of the generic-action comparison for `Sp_{2n}` and `SO_{2n+1}`

The general comparison `Tempered.ClassicalGenericActionStatement` implies its specialization
`SplitBC.GenericActionStatement` to the standard parabolic subgroups, Jacquet cells and pinned
Whittaker data of split `Sp_{2n}` and `SO_{2n+1}` over a p-adic field.
-/

namespace Langlands.Endoscopy.SplitBC

universe u v w i g r o a j t m y l e d h b x s k

/-- `Tempered.ClassicalGenericActionStatement` implies `SplitBC.GenericActionStatement` at the
same universe levels. -/
def GenericActionReductionStatement : Prop :=
  Tempered.ClassicalGenericActionStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k} →
    GenericActionStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k}

end Langlands.Endoscopy.SplitBC
