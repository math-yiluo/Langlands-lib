import Langlands.Endoscopy.CoTempered.MixedTailFamily

/-! # Preceding derivative for case (4c) within the degree bound -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.ECR Finsupp Multiset
universe w v a
namespace MixedPredecessor
variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p)

/-- The two inductions by a pair of blocks and their endpoint deletions.
Branching is used only for a removal below the original parameter or for
a shortened pair whose output parameter lies below the even tail. -/
structure Line where
  A : Module.End ℕ (X.U →₀ ℕ)
  L : Module.End ℕ (X.U →₀ ℕ)
  R : Module.End ℕ (X.U →₀ ℕ)
  B : Module.End ℕ (X.U →₀ ℕ)
  pair : PairDerivative (X.jac C.ρ C.d) A L R B
  faithful : ∀ v, B v = 0 → v = 0
  remove : ∀ ξ, X.param ξ ≤ φ → 2 ≤ (X.param ξ).count (C.ρ,C.d) →
    ∃ u, single (X.code ξ) 1 ≤ A (single (X.code u) 1) ∧
      PairRestriction X.system X.code u A (replicate 2 (C.ρ,C.d)) ∧
      ∀ z, A (single (X.code u) 1) z ≤ 1
  first : ∀ ξ, X.param ξ ≤ φ → (X.param ξ).count (C.ρ,C.d) = 2 →
    X.jac C.ρ C.d (single (X.code ξ) 1) ≠ 0
  short : ∀ u, X.param u + JacquetBlocks.added C.ρ C.d 2 ≤ C.afterEven →
    PairRestriction X.system X.code u B (JacquetBlocks.added C.ρ C.d 2) ∧
    ∀ z, B (single (X.code u) 1) z ≤ 1

variable {X C} (Y : Line X C) (σ : X.Rep)

/-- The two-copy member `s` and the member `r` with all copies removed.
The induction from `s` to the original occurrence is irreducible. -/
structure Reduction where
  l : ℕ
  size : C.m = 2 + 2*l
  s : X.Rep
  r : X.Rep
  count : (X.param s).count (C.ρ,C.d) = 2
  origin : φ = X.param r + replicate C.m (C.ρ,C.d)
  first : X.jac C.ρ C.d (single (X.code s) 1) ≠ 0
  induced : (Y.A ^ l) (single (X.code s) 1) = single (X.code σ) 1

variable {Y σ}

/-- The preceding derivative uses the same four induction operators as the line. -/
def Reduction.previous (D : Reduction Y σ) :
    PreviousDerivative (X.jac C.ρ C.d) (X.code σ) C.m where
  A := Y.A
  L := Y.L
  R := Y.R
  B := Y.B
  pair := Y.pair
  faithful := Y.faithful
  l := D.l
  n := 1
  size := by rw [D.size]; omega
  r := X.code D.s
  induced := D.induced
  base := .inr ⟨rfl,D.first⟩

end MixedPredecessor
open MixedPredecessor

/-- Local branching suffices for the pair restrictions and multiplicity bound
in the even derivative. The construction also identifies the shortened induction. -/
def MixedPredecessorStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p) (Y : Line X C) (σ : X.Rep),
    C.CaseC → X.param σ = φ → (∀ ψ, SeparatesAt X.system ψ) →
    ∃ D : Reduction Y σ, EvenRestriction X.system X.code (σ := σ) D.previous D.s D.r C.ρ C.d ∧
    ∃ τ, (Y.B ^ D.l) (single (X.code D.r) 1) = single (X.code τ) 1 ∧
      X.param τ = C.afterEven ∧ ∀ b e, (b,e) ∈ X.param τ → X.gen τ b e = X.gen σ b e

#check MixedPredecessorStatement
end Langlands.Endoscopy.CoTempered
