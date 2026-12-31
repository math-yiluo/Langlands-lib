import Langlands.Representation.CuspidalInduction.Directions

/-! The composed pair is again a closed product. This supplies the
second product hypothesis in the field change-of-decomposition theorem. -/
noncomputable section
namespace CuspidalInduction
open Langlands
open scoped Pointwise
universe u
variable {G L H : Type u} [Group G] [Group L] [Group H]
  [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace H]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CompactSpace L]
  {ι : L →* G} {j : H →* L} (D : Parahoric.Pair ι) (E : Parahoric.Pair j)

theorem product_stages (p : D.IsProduct) (q : E.IsProduct) :
    (D.stages E).IsProduct := by
  have ul : ∀ a : (D.stages E).U, ∃ u : D.U, ∃ x : E.U, u.val * ι x.val = a.val := by
    intro a
    have h : a.val ∈ ((D.stages E).U : Set G) := a.property
    rw [D.stages_U] at h
    obtain ⟨u,hu,_,⟨x,hx,rfl⟩,e⟩ := h
    exact ⟨⟨u,hu⟩,⟨x,hx⟩,e⟩
  have vr : ∀ b : (D.stages E).V, ∃ y : E.V, ∃ v : D.V, ι y.val * v.val = b.val := by
    intro b
    have h : b.val ∈ ((D.stages E).V : Set G) := b.property
    rw [D.stages_V] at h
    obtain ⟨_,⟨y,hy,rfl⟩,v,hv,e⟩ := h
    exact ⟨⟨y,hy⟩,⟨v,hv⟩,e⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [D.stages_U]
    exact (p.1.isCompact.mul (q.1.isCompact.image D.cont)).isClosed
  · rw [D.stages_V]
    exact ((q.2.1.isCompact.image D.cont).mul p.2.1.isCompact).isClosed
  · rintro ⟨a,h,b⟩ ⟨c,t,d⟩ eq
    obtain ⟨u,x,hx⟩ := ul a
    obtain ⟨y,v,hy⟩ := vr b
    obtain ⟨u',x',hx'⟩ := ul c
    obtain ⟨y',v',hy'⟩ := vr d
    change a.val * ι (j h) * b.val = c.val * ι (j t) * d.val at eq
    rw [← hx,← hy,← hx',← hy'] at eq
    have outer : (u,x.val*j h*y.val,v) = (u',x'.val*j t*y'.val,v') := by
      apply p.2.2.1
      simpa only [map_mul,mul_assoc] using eq
    obtain ⟨rfl,eqm,rfl⟩ := (Prod.mk.inj outer).imp_right Prod.mk.inj
    have inner : (x,h,y) = (x',t,y') := q.2.2.1 eqm
    cases inner
    rw [show a = c from Subtype.ext (hx.symm.trans hx'),
      show b = d from Subtype.ext (hy.symm.trans hy')]
  intro g
  obtain ⟨⟨u,l,v⟩,hg⟩ := p.2.2.2 g
  obtain ⟨⟨x,h,y⟩,hl⟩ := q.2.2.2 l
  change u.val * ι l * v.val = g at hg
  change x.val * j h * y.val = l at hl
  have hu : u.val * ι x.val ∈ ((D.stages E).U : Set G) := by
    rw [D.stages_U]
    exact ⟨_,u.property,_,⟨x.val,x.property,rfl⟩,rfl⟩
  have hv : ι y.val * v.val ∈ ((D.stages E).V : Set G) := by
    rw [D.stages_V]
    exact ⟨_,⟨y.val,y.property,rfl⟩,_,v.property,rfl⟩
  refine ⟨(⟨_,hu⟩,h,⟨_,hv⟩),?_⟩
  change u.val * ι x.val * ι (j h) * (ι y.val * v.val) = g
  rw [← hg,← hl]
  simp only [map_mul,mul_assoc]

end CuspidalInduction
