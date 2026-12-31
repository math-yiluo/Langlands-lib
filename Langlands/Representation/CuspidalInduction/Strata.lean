import Langlands.Representation.CuspidalInduction.ZeroSupport
import Langlands.Representation.CuspidalInduction.Discrete
/-! Dimension by open carriers, with the usual convention for empty
support. Top cells and dimension remain meaningful for noncompact spaces. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
universe u v

structure Strata (T : Type v) [TopologicalSpace T] where
  cell : T → Set T
  grade : T → ℕ
  inside : ∀ x, x ∈ cell x
  same : ∀ {x y}, y ∈ cell x → cell y = cell x
  rank : ∀ {x y}, y ∈ cell x → grade y = grade x
  bounded : ∃ n, ∀ x, grade x ≤ n
  vertex : ∀ x, grade x = 0 → (cell x).Subsingleton
  finite : LocallyFinite (fun c : Set.range cell => c.val)
  frontier : ∀ x y, x ∈ closure (cell y) → cell x = cell y ∨ grade x < grade y

namespace Strata
variable {T : Type v} [TopologicalSpace T] (A : Strata T) (S : Set T)

def dim := sSup (A.grade '' S)
def top := {c : Set T | ∃ x ∈ S, A.grade x = A.dim S ∧ A.cell x = c}
def Saturated : Prop := ∀ x ∈ S, A.cell x ⊆ S

theorem bdd : BddAbove (A.grade '' S) := by
  obtain ⟨n,h⟩ := A.bounded
  exact ⟨n,by rintro _ ⟨x,_,rfl⟩; exact h x⟩

theorem le {x : T} (hx : x ∈ S) : A.grade x ≤ A.dim S :=
  le_csSup (A.bdd S) (Set.mem_image_of_mem _ hx)

theorem high (h : S.Nonempty) : ∃ x ∈ S, A.grade x = A.dim S :=
  Nat.sSup_mem (h.image _) (A.bdd S)

theorem high_cell (h : S.Nonempty) : ∃ c ∈ A.top S, ∃ x ∈ c, x ∈ S := by
  obtain ⟨x,hx,e⟩ := A.high S h
  exact ⟨A.cell x,⟨x,hx,e,rfl⟩,x,A.inside x,hx⟩

theorem belongs {x : T} (hx : x ∈ S) (e : A.grade x = A.dim S) : A.cell x ∈ A.top S :=
  ⟨x,hx,e,rfl⟩

theorem at_top {c : Set T} (hc : c ∈ A.top S) {y : T} (hy : y ∈ c) :
    A.cell y = c ∧ A.grade y = A.dim S := by
  obtain ⟨x,_,e,rfl⟩ := hc
  exact ⟨A.same hy,(A.rank hy).trans e⟩

theorem unique {c : Set T} (hc : c ∈ A.top S) {x : T} (hx : x ∈ closure c)
    (full : A.dim S ≤ A.grade x) : A.cell x = c := by
  obtain ⟨y,_,e,rfl⟩ := hc
  exact (A.frontier x y hx).resolve_right (not_lt.mpr (e.le.trans full))

theorem near (x : T) : ∀ᶠ y in 𝓝 x, x ∈ closure (A.cell y) := by
  filter_upwards [A.finite.closure.eventually_subset (fun _ => isClosed_closure) x] with y hy
  exact hy (show (⟨A.cell y,y,rfl⟩ : Set.range A.cell) ∈
    {i : Set.range A.cell | y ∈ closure i.val} from subset_closure (A.inside y))

theorem near_top (S : Set T) {x : T} (hx : A.grade x = A.dim S) :
    ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ A.cell x := by
  filter_upwards [A.near x] with y hy
  intro hs
  rw [(A.frontier x y hy).resolve_right (not_lt.mpr ((A.le S hs).trans hx.ge))]
  exact A.inside y

theorem discrete {V : Type u} [AddCommGroup V] [Module κ V]
    {P : T → Module.End κ V} (h : A.dim (Function.support P) = 0) :
    LocallyFiniteSupport P := by
  let f : {x : T // P x ≠ 0} → Set.range A.cell := fun x => ⟨A.cell x.val,x.val,rfl⟩
  have inj : Function.Injective f := by
    intro x y eq
    have e : A.cell x.val = A.cell y.val := congrArg Subtype.val eq
    have zero := Nat.eq_zero_of_le_zero (le_trans (A.le _ x.property) h.le)
    exact Subtype.ext (A.vertex x.val zero (A.inside _) (e.symm ▸ A.inside y.val))
  apply (A.finite.comp_injective inj).subset
  intro i x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact A.inside _

end Strata
end CuspidalInduction
