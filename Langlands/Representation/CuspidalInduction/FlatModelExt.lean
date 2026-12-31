import Langlands.Representation.CuspidalInduction.FlatCover

/-! Uniqueness of the actual pointwise product once the ambient subgroups
and the middle inclusion have been fixed. -/
noncomputable section
namespace CuspidalInduction
universe u v
variable {G : Type u} [Group G]

theorem subgroup_image_unique {K : Subgroup G} {A B : Subgroup K}
    (eq : A.map K.subtype = B.map K.subtype) : A = B := by
  have le {M N : Subgroup K} (e : M.map K.subtype = N.map K.subtype) : M ≤ N := by
    intro k hk
    obtain ⟨j,hj,he⟩ := e.le (Subgroup.mem_map_of_mem K.subtype hk)
    exact (show j = k from Subtype.ext he) ▸ hj
  exact le_antisymm (le eq) (le eq.symm)

variable [TopologicalSpace G]

theorem AtPoint.identical {K L U Q : Subgroup G} (D E : AtPoint K L U Q) : D = E := by
  obtain ⟨d,⟨a,b,c,h,k⟩,p,ha,hb⟩ := D
  obtain ⟨e,⟨i,j,f,g,l⟩,q,hi,hj⟩ := E
  have ea : a = i := subgroup_image_unique (ha.trans hi.symm)
  have eb : b = j := subgroup_image_unique (hb.trans hj.symm)
  subst i j
  rfl

theorem FlatModel.identical {T : Type v} {K : T → Subgroup G} (A B : FlatModel K)
    (pts : A.pts = B.pts) (levi : A.L = B.L) (pos : A.U = B.U) (neg : A.Q = B.Q) :
    A = B := by
  obtain ⟨a,l,u,q,c,d⟩ := A
  obtain ⟨b,m,v,r,f,e⟩ := B
  change a = b at pts
  change l = m at levi
  change u = v at pos
  change q = r at neg
  subst b m v r
  have same : d = e := funext fun _ => funext fun _ => AtPoint.identical _ _
  subst e
  rfl

end CuspidalInduction
