import Langlands.Representation.CuspidalInduction.Drop
/-! At a common subdivision, the entire index is functorial under a
representation isomorphism. Actual equality of chosen apartment labels
between two abstract systems is not an input. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] {T : Type v}

section DepthEquiv
variable {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {W : Type z} [AddCommGroup W] [Module κ W] {σ : Representation κ G W}

theorem Occurs.equiv (a : π.Equiv σ) {K : Subgroup G} (h : Occurs π K) : Occurs σ K := by
  obtain ⟨x,ne,hx⟩ := h
  refine ⟨a.toLinearEquiv x,fun e => ne (a.toLinearEquiv.map_eq_zero_iff.mp e),?_⟩
  intro k
  have he : a.toLinearEquiv (π k.val x) = σ k.val (a.toLinearEquiv x) :=
    a.toIntertwiningMap.isIntertwining _ _ k.val x
  exact he.symm.trans (congrArg a.toLinearEquiv (hx k))

theorem depth_equiv (a : π.Equiv σ) (K : T → ℝ≥0 → Subgroup G) :
    depth π K = depth σ K := by
  apply congrArg sInf
  ext s
  exact exists_congr fun _ => ⟨Occurs.equiv a,Occurs.equiv a.symm⟩

end DepthEquiv

namespace Stage
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {W : Type (max u uk)} [AddCommGroup W] [Module κ W] {σ : Representation κ G W}
    {D : Geometry G T} {b : ℝ≥0} {l : List ℝ≥0}
    {F : Stage D π b l} {B : Stage D σ b l} {a : π.Equiv σ}

def Linked (F : Stage D π b l) (B : Stage D σ b l) (a : π.Equiv σ) : Prop :=
  ∀ x v, a.toLinearEquiv (F.P x v) = B.P x (a.toLinearEquiv v)

namespace Linked
variable (h : F.Linked B a)

include h in
theorem reverse : B.Linked F a.symm := by
  intro x w
  change a.toLinearEquiv.symm (B.P x w) = F.P x (a.toLinearEquiv.symm w)
  apply a.toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply,h,LinearEquiv.apply_symm_apply]

include h in
theorem sub : Function.support F.P ⊆ Function.support B.P := by
  intro x hx e
  apply hx
  apply LinearMap.ext
  intro v
  apply a.toLinearEquiv.injective
  rw [h,e]
  exact (map_zero _).symm

include h in
theorem support : Function.support F.P = Function.support B.P :=
  Set.Subset.antisymm h.sub h.reverse.sub

include h in
theorem dim : F.dim = B.dim := congrArg (D.grid b l).A.dim h.support

include h in
theorem matches_cut : F.cut.Matches B.cut a.toLinearEquiv := by
  refine ⟨fun g v => a.toIntertwiningMap.isIntertwining _ _ g v,rfl,h,?_⟩
  intro x i
  have eq : F.top = B.top := congrArg (D.grid b l).A.top h.support
  let c : B.top := ⟨i.val.1.val,eq ▸ i.val.1.property⟩
  let j : B.Index := ⟨c,i.val.2⟩
  exact ⟨⟨j,i.property⟩,rfl,rfl,F.base _,F.base_mem i.val.1,F.base_mem i.val.1⟩

include h in
theorem first : F.cut.first = B.cut.first :=
  h.matches_cut.first_eq h.reverse.matches_cut

include h in
theorem commute  {r s : ℝ≥0} (hr : r < b) (hs : s < b)
    (e : r = s) (x : T) (v : V) :
    a.toLinearEquiv (F.cut.purified hr x v) = B.cut.purified hs x (a.toLinearEquiv v) := by
  subst s
  exact h.matches_cut.commute h.reverse.matches_cut hr x v

end Linked
end Stage
end CuspidalInduction
