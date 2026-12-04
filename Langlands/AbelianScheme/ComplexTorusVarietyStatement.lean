import Langlands.AbelianScheme.ComplexRiemannStatement
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemePoints

/-! # Smooth proper complex schemes uniformized by a polarized complex torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.PointManifold

attribute [local instance] rationalSchemeTopology

/-- A uniformization of the complex points of a smooth scheme `X` of relative dimension `d`
over `Spec ℂ` by the complex torus `ℂ^d / Λ`: a surjective analytic local diffeomorphism
`ℂ^d → X(ℂ)`, for the analytic atlas `smoothSchemePointCharts`, whose fibres are exactly the
cosets of `Λ`. -/
structure ComplexTorusUniformization (X : Over ComplexBase) {d : ℕ}
    (hX : SmoothOfRelativeDimension d X.hom) (Λ : Submodule ℤ (Fin d → ℂ)) where
  /-- The uniformizing map. -/
  toFun : (Fin d → ℂ) → RationalPoint ℂ X
  /-- The map is an analytic local diffeomorphism. -/
  isLocalDiffeomorph :
    letI := smoothSchemePointCharts hX
    IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω toFun
  /-- Every complex point is attained. -/
  surjective : Function.Surjective toFun
  /-- Two vectors have the same image exactly when they differ by a lattice vector. -/
  eq_iff (x y : Fin d → ℂ) : toFun x = toFun y ↔ x - y ∈ Λ

/-- Riemann's theorem in its variety form: a complex torus `ℂ^d / Λ` with an integral Riemann
form is the analytic space of a smooth proper scheme of relative dimension `d` over `Spec ℂ`. -/
def ComplexTorusVarietyStatement : Prop :=
  ∀ (d : ℕ) (Λ : Submodule ℤ (Fin d → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
    ComplexRiemannForm Λ →
    ∃ (X : Over ComplexBase) (hX : SmoothOfRelativeDimension d X.hom),
      IsProper X.hom ∧ Nonempty (ComplexTorusUniformization X hX Λ)

end Langlands.AbelianScheme
