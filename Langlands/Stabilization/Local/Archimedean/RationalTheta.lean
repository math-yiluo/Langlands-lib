import Langlands.Stabilization.Local.CompactTheta
import Mathlib.Topology.Algebra.Module.Basic

/-! # Continuous descent for the rational theta recursion (MW IX.5.5)

Use `CompactSystem` with almost compact tests throughout and with the rational constant terms
in the triangular array `cφ`. Only topological density of the span of conjugation differences
in the orbital kernel is needed. -/

noncomputable section

open Finset Langlands.Endoscopy.SimultaneousTransfer Classical

namespace Langlands.Stabilization.Local.Archimedean

universe u v w t r

section

variable {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
  (C : CompactSystem A) {V : Type t} [AddCommGroup V] [Module ℂ V]
  (φ : ∀ G, (A G).Test →ₗ[ℂ] V)

/-- The difference defining `θ^{rat,G̃}_M̃` on tests. The lower maps use the well-founded
quotient recursion `CompactSystem.compactTheta` with rational constant terms. -/
def rationalTheta (G : ι) : (A G).Test →ₗ[ℂ] V :=
  φ G - ∑ L ∈ univ.filter (· < G), (C.compactTheta φ L).comp (C.cφ L G)

/-- Normalized differences at the level of compact tests, indexed by `y` (a conjugating element
and a compact test), and the associated sums of proper parabolic terms grouped by Levi. -/
def RationalConjugation {Y : ι → Type r} (δ : ∀ G, Y G → (A G).Test)
    (q : ∀ G, Y G → ∀ K, (A K).Test) : Prop :=
  ∀ G y, φ G (δ G y) = ∑ K ∈ univ.filter (· < G), φ K (q G y K) ∧
    ∀ L, L < G → C.cφ L G (δ G y) =
      ∑ K ∈ univ.filter (· < G), C.cφ L K (q G y K)

end

/-- The rational recursion descends continuously and uniquely to the orbital quotients.
The hypotheses on the normalized differences only involve their closed span and the
conjugation formulas for the two systems of constant terms. -/
def RationalThetaStatement : Prop :=
  ∀ {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
    [∀ G, TopologicalSpace (A G).Test] (C : CompactSystem A)
    {V : Type t} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [T2Space V] (φ : ∀ G, (A G).Test →ₗ[ℂ] V),
    (∀ G, Continuous (φ G)) → (∀ L G, L < G → Continuous (C.cφ L G)) →
    ∀ {Y : ι → Type r} (δ : ∀ G, Y G → (A G).Test) (q : ∀ G, Y G → ∀ K, (A K).Test),
      (∀ G, ((A G).kernel : Set (A G).Test) ⊆ closure
        (Submodule.span ℂ (Set.range (δ G)) : Set (A G).Test)) →
      RationalConjugation C φ δ q →
      (∀ G, Continuous (rationalTheta C φ G)) ∧
      (∀ G y, rationalTheta C φ G (δ G y) = 0) ∧
      (∀ G f, C.compactTheta φ G ((A G).classOf f) = rationalTheta C φ G f) ∧
      (∀ G, Continuous (C.compactTheta φ G)) ∧
      C.Expansion φ (C.compactTheta φ) ∧
      ∀ θ : CompactSystem.Row A V, C.Recursion φ θ → θ = C.compactTheta φ

end Langlands.Stabilization.Local.Archimedean
