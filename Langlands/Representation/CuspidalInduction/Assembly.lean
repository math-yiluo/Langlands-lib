import Langlands.Representation.CuspidalInduction.Discrete

/-! A finite sequence of functorial refinements gives the required orbit.
Extend each sequence constantly when it reaches dimension zero. Two sequences can
then be compared at a common index without identifying their intermediate cellulations. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G]
  {X : Type v} [TopologicalSpace X] [MulAction G X]

structure Refinements (A : SmoothRep.{uk,u,w} κ G) (seg : X → X → Set X)
    (K : X → ℝ≥0 → Subgroup G) where
  P : ℕ → X → Module.End κ A
  dim : ℕ → ℕ
  nonzero : ∀ n, ∃ x, P n x ≠ 0
  equivariant : ∀ n g x v, P n (g • x) (A.representation g v) = A.representation g (P n x v)
  idem : ∀ n x v, P n x (P n x v) = P n x v
  convex : ∀ n x z, ∀ y ∈ seg x z, ∀ v, P n z (P n y (P n x v)) = P n z (P n x v)
  initial : ∀ x, LinearMap.range (P 0 x) ≤ fixedVectors A.representation
    (K x (depth A.representation K))
  refines : ∀ n x v, P n x (P (n+1) x v) = P (n+1) x v
  drop : ∀ n, 0 < dim n → dim (n+1) < dim n
  stopped : ∀ n, dim n = 0 → dim (n+1) = 0 ∧ P (n+1) = P n
  vertices : ∀ n, dim n = 0 → LocallyFiniteSupport (P n)

variable {seg : X → X → Set X} {K : X → ℝ≥0 → Subgroup G}
namespace Refinements
variable {A : SmoothRep.{uk,u,w} κ G} (R : Refinements A seg K)

def last : X → Module.End κ A := R.P (R.dim 0)

theorem dim_last : R.dim (R.dim 0) = 0 :=
  terminal_by_initial_dimension R.dim R.drop (fun i h => (R.stopped i h).1)

theorem stable {n : ℕ} (hn : R.dim 0 ≤ n) : R.dim n = 0 ∧ R.P n = R.last := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨R.dim_last,rfl⟩
  | succ n _ ih =>
    obtain ⟨hz,hp⟩ := R.stopped n ih.1
    exact ⟨hz,hp.trans ih.2⟩

theorem separated (arcs : HasArcs seg) : SeparatedFamily A.representation R.last :=
  separated_of_convex arcs (R.vertices _ R.dim_last) (R.equivariant _) (R.idem _) (R.convex _)

theorem fixed (x : X) :
    LinearMap.range (R.last x) ≤ fixedVectors A.representation (K x (depth A.representation K)) :=
  (refinement_to_initial R.P R.refines (R.dim 0) x).trans (R.initial x)

end Refinements

theorem naturalChoice_of_refinements [IsTopologicalGroup G]
    (arcs : HasArcs seg) (C : SmoothRep.{uk,u,w} κ G → Prop)
    (hi : ∀ A, C A → A.IsIrreducible)
    (minimum : ∀ A, C A → IsLeast (depths A.representation K) (depth A.representation K))
    (openStab : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))
    (adm : ∀ A, C A → ∀ x, FiniteDimensional κ
      (fixedVectors A.representation (K x (depth A.representation K))))
    (R : ∀ A, C A → Refinements A seg K)
    (transport_steps : ∀ A B h k (a : Representation.Equiv A.representation B.representation) n x v,
      a.toLinearEquiv ((R A h).P n x v) = (R B k).P n x (a.toLinearEquiv v)) :
    NaturalChoice K C := by
  refine naturalChoice_of_projectors C (fun A h => (R A h).last) hi
    (fun A h => (R A h).separated arcs) minimum
    (fun A h => (R A h).nonzero _) openStab
    (fun A h => (R A h).fixed) adm ?_
  intro A B h k a x v
  have he := transport_steps A B h k a (max ((R A h).dim 0) ((R B k).dim 0)) x v
  rw [((R A h).stable (le_max_left _ _)).2, ((R B k).stable (le_max_right _ _)).2] at he
  exact he
end CuspidalInduction
