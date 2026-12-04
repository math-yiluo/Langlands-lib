import Langlands.AbelianScheme.ComplexRiemannStatement

/-! # Uniformization of a polarized complex torus by an abelian scheme -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.AbelianScheme

/-- A complex torus `ℂ^d / Λ` with an integral Riemann form is uniformized by an actual
abelian scheme over `Spec ℂ`: there is a continuous surjective additive map from `ℂ^d`
onto its complex points with kernel exactly `Λ`, along which every local regular
function is complex analytic. -/
def ComplexTorusUniformizationStatement : Prop :=
  ∀ (d : ℕ) (Λ : Submodule ℤ (Fin d → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
    ComplexRiemannForm Λ →
    ∃ (A : AbelianScheme ComplexBase) (ψ : (Fin d → ℂ) →+ ComplexPoints A),
      Continuous[_, complexPointTopology A] ψ ∧ Function.Surjective ψ ∧
      (∀ x, ψ x = 0 ↔ x ∈ Λ) ∧
      ∀ (x : Fin d → ℂ) (U : A.X.left.Opens) (a : Γ(A.X.left, U)),
        (ψ x).toMul.left (IsLocalRing.closedPoint ℂ) ∈ U →
          AnalyticAt ℂ (fun y => complexLocalValue A (ψ y) U a) x

end Langlands.AbelianScheme
