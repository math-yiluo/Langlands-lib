import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Analysis.SeveralComplex.RealSliceIdentity
import Mathlib.Analysis.Meromorphic.Basic

/-! # Restriction of weak meromorphic families to generic imaginary lines -/

noncomputable section

open Filter Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open scoped Topology Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u

/-- Near the origin, the exceptional set is contained in the zero locus of a
nontrivial holomorphic function. -/
def HasLocalDivisor {n : ℕ} (U : Set (Fin n → ℂ)) : Prop :=
  ∃ (W : Set (Fin n → ℂ)) (b : (Fin n → ℂ) → ℂ), IsOpen W ∧ IsPreconnected W ∧
    0 ∈ W ∧ DifferentiableOn ℂ b W ∧ (∃ z ∈ W, b z ≠ 0) ∧ ∀ z ∈ W, b z ≠ 0 → z ∈ U

/-- Weakly holomorphic curves into a Banach space are analytic in norm.
On a generic imaginary line the weak meromorphic quotient restricts to a
norm-meromorphic germ, with the punctured line in its domain near the origin. -/
def WeakRayStatement : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V],
    (∀ (h : ℂ → V) (W : Set ℂ), IsOpen W → 0 ∈ W →
      (∀ φ : StrongDual ℂ V, DifferentiableOn ℂ (fun z => φ (h z)) W) → AnalyticAt ℂ h 0) ∧
    ∀ (n : ℕ) (F : (Fin n → ℂ) → V) (U : Set (Fin n → ℂ)),
      IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) F U → HasLocalDivisor U →
      ∃ A : Set (Fin n → ℝ), IsOpen A ∧ Dense A ∧ ∀ ξ ∈ A,
        (∀ᶠ t in 𝓝[≠] (0 : ℝ), realSlice 0 (t • ξ) ∈ U) ∧
        MeromorphicAt (fun t : ℝ => F (realSlice 0 (t • ξ))) 0

end Langlands.Stabilization.Local.WeightedReal
