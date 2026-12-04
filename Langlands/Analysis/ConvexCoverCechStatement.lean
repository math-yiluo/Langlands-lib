import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Exactness of the Čech complex of a convex open cover

The ordered nerve of a family of sets `U : S → Set X` has as `p`-simplices the tuples
`(s₀, …, s_p)` of indices whose sets have a common point (`CechSimplex`). Functions on these
simplices with values in an additive group `W`, with the alternating sum of the face maps
(`cechDifferential`), form the ordered Čech complex of the family with constant coefficients.

`ConvexCoverCechExactStatement` states that for a family of open convex subsets of a
finite-dimensional real normed space whose union is convex, the augmented ordered Čech complex
with coefficients in a finite-dimensional real vector space is exact: the `0`-cocycles are the
constant functions and every cocycle of positive degree is a coboundary. When the union is
nonempty it is convex, hence contractible, and so is every nonempty finite intersection of the
sets; by the nerve theorem (Hatcher, *Algebraic Topology*, Corollary 4G.3), applied to the
cover of the union by its nonempty members, the nerve of that cover is then contractible, and
the ordered Čech complex computes its cohomology. When the union is empty there are no
simplices, every cochain group has a single element, and both conclusions hold trivially.
This file states the exactness and does not prove it. See `ConvexCoverCechStatement.md`. -/

set_option autoImplicit false

namespace Langlands.Analysis

universe u v w

/-- The ordered `p`-simplices of the nerve of a family of sets `U : S → Set X`: the tuples
`(s₀, …, s_p)` of indices whose sets `U s₀, …, U s_p` have a common point. Repeated indices
are allowed. -/
def CechSimplex {X : Type u} {S : Type v} (U : S → Set X) (p : ℕ) : Type v :=
  {σ : Fin (p + 1) → S // (⋂ i, U (σ i)).Nonempty}

namespace CechSimplex

variable {X : Type u} {S : Type v} {U : S → Set X} {p : ℕ}

/-- The `j`-th face `(s₀, …, ŝ_j, …, s_{p+1})` of a `(p + 1)`-simplex, which omits its
vertex `j`. -/
def face (σ : CechSimplex U (p + 1)) (j : Fin (p + 2)) : CechSimplex U p :=
  ⟨fun i => σ.1 (j.succAbove i), by
    obtain ⟨x, hx⟩ := σ.2
    exact ⟨x, Set.mem_iInter.2 fun i => Set.mem_iInter.1 hx (j.succAbove i)⟩⟩

end CechSimplex

/-- The differential of the ordered Čech complex of `U` with constant coefficients `W`:
`(δ c)(s₀, …, s_{p+1}) = ∑ⱼ (-1)ʲ c(s₀, …, ŝ_j, …, s_{p+1})`. -/
def cechDifferential {X : Type u} {S : Type v} (U : S → Set X) (W : Type w) [AddCommGroup W]
    (p : ℕ) (c : CechSimplex U p → W) : CechSimplex U (p + 1) → W :=
  fun σ => ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • c (σ.face j)

/-- Exactness of the augmented ordered Čech complex of a convex open cover of a convex set.
Let `U : S → Set E` be a family of open convex subsets of a finite-dimensional real normed
space `E` whose union is convex, and let `W` be a finite-dimensional real vector space. Then
the `0`-cocycles of the ordered Čech complex of `U` with coefficients `W` are constant, and
every cocycle of degree `p + 1` is the differential of a cochain of degree `p`. -/
def ConvexCoverCechExactStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Type v) (U : S → Set E), (∀ s, IsOpen (U s)) → (∀ s, Convex ℝ (U s)) →
    Convex ℝ (⋃ s, U s) →
    ∀ (W : Type w) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      (∀ c : CechSimplex U 0 → W, cechDifferential U W 0 c = 0 → ∃ x : W, ∀ σ, c σ = x) ∧
      ∀ (p : ℕ) (c : CechSimplex U (p + 1) → W), cechDifferential U W (p + 1) c = 0 →
        ∃ b : CechSimplex U p → W, cechDifferential U W p b = c

end Langlands.Analysis
