import Langlands.Ngo.Hitchin.PicardAwayLabels

/-! # Separating marked and unmarked branch data -/

noncomputable section
open scoped Classical
namespace Langlands.Ngo.Hitchin.DiscProduct
universe u v w r t

variable {X : Type u} [TopologicalSpace X] {s : Finset X} {B : Type v}
  {T : B → Type w} {origin : ∀ b, T b → Prop}
  {Y : s → Type r} {L : X → Type t} [∀ x, CommGroup (L x)]

/-- Branch identifications on the marked and unmarked closed points. The
normalization of the origin is needed only away from the marks. -/
structure BranchSplitting (s : Finset X) (T : B → Type w) (origin : ∀ b, T b → Prop)
    (Y : s → Type r) (L : X → Type t) [∀ x, CommGroup (L x)] where
  index : {x : X // IsClosed ({x} : Set X)} ≃ B
  closed : ∀ x : s, IsClosed ({x.val} : Set X)
  marked : ∀ x : s, T (index ⟨x, closed x⟩) ≃ Y x
  away : ∀ x, ∀ h : IsClosed ({x} : Set X), x ∉ s → T (index ⟨x,h⟩) ≃ L x
  neutral : ∀ x h hx z, away x h hx z = 1 ↔ origin _ z

namespace BranchSplitting
variable (D : BranchSplitting s T origin Y L)
abbrev Closed (X : Type u) [TopologicalSpace X] := {x : X // IsClosed ({x} : Set X)}
abbrev Supported (origin : ∀ b, T b → Prop) := {f : ∀ b, T b // {b | ¬ origin b (f b)}.Finite}
abbrev Pairs (Y : s → Type r) (L : X → Type t) [∀ x, CommGroup (L x)] :=
  (∀ x : s, Y x) × awayClasses s L
local notation "C₀" => Closed X
local notation "Z₀" => Supported origin
local notation "P₀" => Pairs Y L

theorem away_ext {a b : awayClasses s L}
    (h : ∀ x, IsClosed ({x} : Set X) → x ∉ s → a.val x = b.val x) : a = b := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ s
  · rw [a.property.1 x hx, b.property.1 x hx]
  by_cases hc : IsClosed ({x} : Set X)
  · exact h x hc hx
  obtain ⟨i, hi, ha⟩ := a.property.2
  obtain ⟨j, hj, hb⟩ := b.property.2
  rw [ha x (fun h => hc (hi ⟨x,h⟩)), hb x (fun h => hc (hj ⟨x,h⟩))]

/-- The unmarked part extends by the identity at the marks and at nonclosed points. -/
def labels (f : Z₀) : awayClasses s L := by
  refine ⟨fun x => if h : IsClosed ({x} : Set X) then
      if hx : x ∈ s then 1 else D.away x h hx (f.val (D.index ⟨x,h⟩)) else 1, ?_, ?_⟩
  · intro x hx
    simp [hx]
  · have hf := (f.property.preimage D.index.injective.injOn).image Subtype.val
    refine ⟨hf.toFinset, ?_, ?_⟩
    · intro x
      obtain ⟨y, _, hy⟩ := hf.mem_toFinset.mp x.property
      rw [← hy]
      exact y.property
    · intro x hx
      dsimp only
      split
      · rename_i h
        split
        · rfl
        · rename_i hs
          apply (D.neutral x h hs _).mpr
          exact of_not_not fun he => hx (hf.mem_toFinset.mpr ⟨⟨x,h⟩, he, rfl⟩)
      · rfl

theorem labels_apply (f : Z₀) (x : X) (h : IsClosed ({x} : Set X)) (hx : x ∉ s) :
    (D.labels f).val x = D.away x h hx (f.val (D.index ⟨x,h⟩)) := by
  simp [labels, h, hx]

def split (f : Z₀) : P₀ :=
  (fun x => D.marked x (f.val (D.index ⟨x,D.closed x⟩)), D.labels f)

private theorem split_injective : Function.Injective D.split := by
  intro f g e
  apply Subtype.ext
  funext b
  obtain ⟨⟨x,h⟩,rfl⟩ := D.index.surjective b
  by_cases hx : x ∈ s
  · exact (D.marked ⟨x,hx⟩).injective (congrFun (congrArg Prod.fst e) ⟨x,hx⟩)
  · have he := congrArg (fun a : P₀ => a.2.val x) e
    change (D.labels f).val x = (D.labels g).val x at he
    rw [D.labels_apply f x h hx, D.labels_apply g x h hx] at he
    exact (D.away x h hx).injective he

private theorem split_surjective : Function.Surjective D.split := by
  rintro ⟨y,a⟩
  let g : ∀ x : C₀, T (D.index x) := fun x =>
    if hx : x.val ∈ s then (D.marked ⟨x,hx⟩).symm (y ⟨x,hx⟩)
    else (D.away x x.property hx).symm (a.val x)
  let f := Equiv.piCongrLeft T D.index g
  have hf (x : C₀) : f (D.index x) = g x := Equiv.piCongrLeft_apply_apply T D.index g x
  have hm (x : s) : D.marked x (f (D.index ⟨x,D.closed x⟩)) = y x := by
    rw [hf]
    simp [g, x.property]
  have ha (x : X) (h : IsClosed ({x} : Set X)) (hx : x ∉ s) :
      D.away x h hx (f (D.index ⟨x,h⟩)) = a.val x := by
    rw [hf]
    simp [g, hx]
  have hs : {b | ¬ origin b (f b)}.Finite := by
    obtain ⟨t, _, ht⟩ := a.property.2
    apply Set.finite_of_finite_preimage (f := D.index) _ (fun b _ => D.index.surjective b)
    refine ((s ∪ t).finite_toSet.preimage (f := @Subtype.val X _)
      Subtype.val_injective.injOn).subset ?_
    rintro ⟨x,h⟩ he
    change x ∈ s ∪ t
    by_contra hn
    have hst := mt Finset.mem_union.mpr hn
    exact he ((D.neutral x h (not_or.mp hst).1 _).mp
      ((ha x h (not_or.mp hst).1).trans (ht x (not_or.mp hst).2)))
  refine ⟨⟨f,hs⟩, Prod.ext (funext hm) (away_ext ?_)⟩
  intro x h hx
  exact (D.labels_apply _ x h hx).trans (ha x h hx)

/-- The finite-support branch product is the product of the marked data and the
unmarked classes. -/
def equiv : Z₀ ≃ P₀ := Equiv.ofBijective D.split ⟨D.split_injective, D.split_surjective⟩

theorem equiv_marked (f : Z₀) (x : s) :
    (D.equiv f).1 x = D.marked x (f.val (D.index ⟨x,D.closed x⟩)) := rfl

theorem equiv_away (f : Z₀) (x : X) (h : IsClosed ({x} : Set X)) (hx : x ∉ s) :
    (D.equiv f).2.val x = D.away x h hx (f.val (D.index ⟨x,h⟩)) := D.labels_apply f x h hx

end BranchSplitting
end Langlands.Ngo.Hitchin.DiscProduct
