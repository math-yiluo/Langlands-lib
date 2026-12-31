import Langlands.Representation.CuspidalInduction.CompactMatches
/-! Equality of first depths and transport of purified projections
under an equivalence on compact subgroups. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] {T : Type v}

namespace Stage
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {W : Type (max u uk)} [AddCommGroup W] [Module κ W] {σ : Representation κ G W}
    {D : Geometry G T} {b : ℝ≥0} {l : List ℝ≥0}
    {F : Stage D π b l} {B : Stage D σ b l} {a : CompactEquiv π σ}

def CompactLinked (F : Stage D π b l) (B : Stage D σ b l) (a : CompactEquiv π σ) : Prop :=
  ∀ x v, a.lin (F.P x v) = B.P x (a.lin v)

namespace CompactLinked
variable (h : F.CompactLinked B a)

include h in
theorem reverse : B.CompactLinked F a.symm := by
  intro x w
  change a.lin.symm (B.P x w) = F.P x (a.lin.symm w)
  apply a.lin.injective
  rw [LinearEquiv.apply_symm_apply,h,LinearEquiv.apply_symm_apply]

include h in
theorem sub : Function.support F.P ⊆ Function.support B.P := by
  intro x hx e
  apply hx
  apply LinearMap.ext
  intro v
  apply a.lin.injective
  rw [h,e]
  exact (map_zero _).symm

include h in
theorem support : Function.support F.P = Function.support B.P :=
  Set.Subset.antisymm h.sub h.reverse.sub

include h in
theorem dim : F.dim = B.dim := congrArg (D.grid b l).A.dim h.support

include h in
theorem matches_cut : F.cut.CompactMatches B.cut a.lin := by
  refine ⟨fun x s => a.acts _ (D.compact x s),rfl,h,?_⟩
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
    a.lin (F.cut.purified hr x v) = B.cut.purified hs x (a.lin v) := by
  subst s
  exact h.matches_cut.commute h.reverse.matches_cut hr x v

end CompactLinked
end Stage
end CuspidalInduction
