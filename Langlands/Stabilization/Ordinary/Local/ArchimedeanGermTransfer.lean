import Langlands.Endoscopy.Weighted.OrbitalGerm
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Transfer of radial derivatives in local orbital duals -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped ContDiff

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Ordinary.Local

/-- Finite combinations of pairs consisting of an ordinary transfer row and
its matching target evaluation. The target index must lie in `V`. -/
def orbitalPairs {A B : Tests.{u,v}} (m : Matching A B) (V : Set B.Index) :
    Submodule ℂ (Dist A × Dist B) :=
  Submodule.span ℂ ((fun k : m.regular =>
    (∑ i ∈ (m.coeff k).support, m.coeff k i • A.eval i, B.eval k.val)) ''
      {k | k.val ∈ V})

/-- On a locally dense regular set the families need only be finite
combinations of matched rows shrinking to the target class. Their testwise
smooth extensions have matching radial derivatives of every order at zero. -/
def ArchimedeanGermTransferStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (m : Matching A B) (T : A.Q →ₗ[ℂ] B.Q), m.IsTransfer T →
    ∀ (L : Filter A.Index) (L' : Filter B.Index), RowsNear m L L' →
    Detects B L' m.regular →
    ((geometricAt B L').map T.dualMap ≤ geometricAt A L) ∧
    (∀ (f : A.Q) (g : B.Q),
      (∀ᶠ k in L', k ∈ m.regular → B.eval k (T f) = B.eval k g) ↔
      ∀ δ ∈ geometricAt B L', T.dualMap δ f = δ g) ∧
    ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E),
      closure U ∈ 𝓝 (0 : E) →
      ∀ (a : E → Dist A) (b : E → Dist B),
        (∀ f, ContDiffAt ℝ ∞ (fun x => a x f) 0) →
        (∀ g, ContDiffAt ℝ ∞ (fun x => b x g) 0) →
        (∀ V ∈ L', ∀ᶠ x in 𝓝[U] 0, (a x, b x) ∈ orbitalPairs m V) →
        ∀ (n : ℕ) (d : Fin n → E), ∃ δ ∈ geometricAt B L',
          T.dualMap δ ∈ geometricAt A L ∧
          (∀ f, T.dualMap δ f = iteratedFDeriv ℝ n (fun x => a x f) 0 d) ∧
          (∀ g, δ g = iteratedFDeriv ℝ n (fun x => b x g) 0 d)

end Langlands.Stabilization.Ordinary.Local
