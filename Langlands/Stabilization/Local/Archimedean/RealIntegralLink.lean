import Langlands.Stabilization.Local.Archimedean.RealStableIntegral

/-! # Compact theta composition and the real weighted integral link (MW IX.5.12–13) -/

noncomputable section
open Classical Finset Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Archimedean
open CompactSystem

variable {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)} (N : RealIntegralNode M D)

/-- Ordinary constant terms and the extension of the invariant orbital rows
from compact tests to the almost compact quotient. The restriction to compact
tests is prescribed by the invariant recursion with the normalized `weightedJ`. -/
structure RealInvariantRows where
  j : ∀ L, (N.X L).tests.Q →ₗ[ℂ] (N.X L).Iac
  inc : ∀ L, (N.X L).Includes (j L)
  φ : ∀ L G, (N.X G).tests.Test →ₗ[ℂ] (N.X L).Iac
  off : ∀ L G, ¬ L ≤ G → φ L G = 0
  diag : ∀ G f, φ G G f = j G ((N.X G).tests.classOf f)
  I : ∀ L, D →ₗ[ℂ] (N.X L).Iac →ₗ[ℂ] ℂ
  invariant : ∀ G δ f, I G δ (j G ((N.X G).tests.classOf f)) =
    (N.Y G).J (N.pair G) M.D.dg D (N.span G) δ f -
      ∑ L ∈ univ.filter (· < G), I L δ (φ L G f)

namespace RealInvariantRows
variable {N} (R : RealInvariantRows N)

/-- Ordinary compact theta in the indicated slot, on test classes by representatives. -/
def theta (L G : N.L) := N.C.compactTheta (R.φ L) G

/-- The compact-test invariant weighted row on representatives. -/
def ordinary (G : N.L) (δ : D) : (N.X G).tests.Q →ₗ[ℂ] ℂ :=
  ((N.Y G).J (N.pair G) M.D.dg D (N.span G) δ -
    ∑ L ∈ univ.filter (· < G), (R.I L δ).comp (R.φ L G)).comp (representative (N.X G).tests)

end RealInvariantRows

/-- IX.5.12 under the defining relation (2), and IX.5.13 (5) for the
same compact array. Both formulas hold on tests and on representatives. -/
def RealIntegralLinkStatement : Prop :=
  ∀ {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)} (N : RealIntegralNode M D)
    (R : RealInvariantRows N),
    (∀ m : N.L, (∀ L, m ≤ L) →
      ∀ (ψ : ∀ L G, (N.X G).tests.Test →ₗ[ℂ] (N.X L).Iac)
        (Q : ∀ L, (N.X L).Iac →ₗ[ℂ] (N.X m).Iac), Q m = LinearMap.id →
      (∀ G f, R.φ m G f - ψ m G f = ∑ L ∈ univ.filter (m < ·), Q L (ψ L G f)) →
      (∀ G f, rationalTheta N.C (R.φ m) G f =
        ∑ L, Q L (rationalTheta N.C (ψ L) G f)) ∧
      ∀ G f, R.theta m G f = ∑ L, Q L (N.C.compactTheta (ψ L) G f)) ∧
    (∀ G δ f, R.ordinary G δ f = R.I G δ (R.j G f)) ∧
    (∀ δ G f, realCompactIntegral N.C N.Y N.pair M.D.dg D N.span δ G f =
      ∑ L, R.I L δ (rationalTheta N.C (R.φ L) G f)) ∧
    ∀ δ f, N.onTest δ (representative N.tests f) = ∑ L, R.I L δ (R.theta L N.top f)

end Langlands.Stabilization.Local.Archimedean
