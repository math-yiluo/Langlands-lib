import Langlands.Representation.CuspidalInduction.Naturality
import Mathlib.Order.Interval.Set.Infinite

/-! Orthogonality at the last step and a finite bound on the number of steps.
The dimension in the descent argument is a natural number. No well-order on real
depths is used. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w
variable {G : Type u} [Group G] {X : Type v}
  {V : Type w} [AddCommGroup V] [Module κ V]

/-- Every nontrivial segment contains a continuous injective arc.
Only the inclusion is used, so this works with a larger convex hull as well. -/
def HasArcs [TopologicalSpace X] (seg : X → X → Set X) : Prop :=
  ∀ x z, x ≠ z → ∃ γ : ℝ → X, ContinuousOn γ (Set.Icc 0 1) ∧
    Set.InjOn γ (Set.Icc 0 1) ∧ γ '' Set.Icc 0 1 ⊆ seg x z

def LocallyFiniteSupport [TopologicalSpace X] (P : X → Module.End κ V) : Prop :=
  LocallyFinite (fun x : {x : X // P x ≠ 0} => ({x.val} : Set X))

theorem vanishes_on_segment [TopologicalSpace X] {seg : X → X → Set X}
    (arcs : HasArcs seg) {P : X → Module.End κ V} (hl : LocallyFiniteSupport P)
    {x z : X} (hxz : x ≠ z) : ∃ y ∈ seg x z, P y = 0 := by
  obtain ⟨γ,hc,hi,hs⟩ := arcs x z hxz
  let B := γ '' Set.Icc (0:ℝ) 1
  have hB : IsCompact B := isCompact_Icc.image_of_continuousOn hc
  have hf := LocallyFinite.finite_nonempty_inter_compact hl hB
  obtain ⟨y,hy,hn⟩ := ((Set.Icc_infinite (zero_lt_one : (0:ℝ) < 1)).image hi).exists_notMem_finite
    (hf.image Subtype.val)
  refine ⟨y, hs hy, ?_⟩
  by_contra e
  exact hn ⟨⟨y,e⟩,⟨y,Set.mem_singleton y,hy⟩,rfl⟩

theorem separated_of_convex [TopologicalSpace X] [MulAction G X]
    {π : Representation κ G V} {P : X → Module.End κ V}
    {seg : X → X → Set X} (arcs : HasArcs seg) (hl : LocallyFiniteSupport P)
    (equiv : ∀ (g : G) (x : X) (v : V), P (g • x) (π g v) = π g (P x v))
    (idem : ∀ x v, P x (P x v) = P x v)
    (convex : ∀ x z, ∀ y ∈ seg x z, ∀ v, P z (P y (P x v)) = P z (P x v)) :
    SeparatedFamily π P := by
  refine ⟨equiv,idem,?_⟩
  intro z x h v
  obtain ⟨y,hy,he⟩ := vanishes_on_segment arcs hl h.symm
  rw [← convex x z y hy v,he,LinearMap.zero_apply,map_zero]

/-- Consider the run continued by the identity once support dimension is zero. -/
theorem terminal_by_initial_dimension (d : ℕ → ℕ)
    (drop : ∀ i, 0 < d i → d (i+1) < d i)
    (stay : ∀ i, d i = 0 → d (i+1) = 0) :
    d (d 0) = 0 := by
  have bound (i : ℕ) : d i ≤ d 0 - i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rcases Nat.eq_zero_or_pos (d i) with h|h
      · rw [stay i h]
        exact Nat.zero_le _
      · have h' := drop i h
        omega
  exact Nat.eq_zero_of_le_zero (by simpa using bound (d 0))

theorem refinement_to_initial (P : ℕ → X → Module.End κ V)
    (refines : ∀ i x v, P i x (P (i+1) x v) = P (i+1) x v) (n : ℕ) (x : X) :
    LinearMap.range (P n x) ≤ LinearMap.range (P 0 x) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rintro _ ⟨v,rfl⟩
    exact ih ⟨_,refines n x v⟩

end CuspidalInduction
