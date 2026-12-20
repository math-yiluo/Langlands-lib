import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Projection

/-! # The spaces `a_M^{G⁰}` and `a_M^G` of a Levi subgroup of a twisted group

Arthur, *The endoscopic classification of representations*, §3.1, p. 126: for a triplet
`G = (G⁰, θ, ω)` and a Levi subgroup `M` of `G⁰`, the space `a_G = a_{G⁰}^θ` is identified with
the coinvariants `a_{G⁰, θ} = a_{G⁰} / {X − Ad(θ) X}`, and `a_M^G` is the null space of the
projection `a_M → a_{G⁰} → a_{G⁰, θ}`. Kottwitz–Shelstad use instead the null space `a_M^{G⁰}`
of `a_M → a_{G⁰}` (Arthur, §3.2, p. 136). This file defines both spaces inside `a_M`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

universe u

/-- The real vector space `a_M` of a Levi subgroup `M` of `G⁰`, with its subspace `a_{G⁰}`, the
null space `a_M^{G⁰}` of the projection `a_M → a_{G⁰}` (a complement of `a_{G⁰}`), and the
automorphism `Ad(θ)` of `a_{G⁰}` (Arthur, §3.1, p. 126). -/
structure TwistedLeviSpaces (V : Type u) [AddCommGroup V] [Module ℝ V] where
  /-- The subspace `a_{G⁰}` of `a_M`. -/
  center : Submodule ℝ V
  /-- The subspace `a_M^{G⁰}`, the null space of the projection `a_M → a_{G⁰}`. -/
  relative : Submodule ℝ V
  isCompl : IsCompl relative center
  /-- The automorphism `Ad(θ)` of `a_{G⁰}`. -/
  theta : center ≃ₗ[ℝ] center

namespace TwistedLeviSpaces

variable {V : Type u} [AddCommGroup V] [Module ℝ V] (S : TwistedLeviSpaces V)

/-- The projection `a_M → a_{G⁰}` with null space `a_M^{G⁰}`. -/
def toCenter : V →ₗ[ℝ] S.center :=
  Submodule.projectionOnto S.center S.relative S.isCompl.symm

/-- The image `{X − Ad(θ) X}` of `Ad(θ) − 1` in `a_{G⁰}`, the null space of the projection
`a_{G⁰} → a_{G⁰, θ} ≅ a_G`; this is the space `a_{G⁰}^G` of Arthur (3.2.5), seen in `a_M`. -/
def thetaRelative : Submodule ℝ V :=
  (LinearMap.range (S.theta.toLinearMap - 1)).map S.center.subtype

/-- Arthur's `a_M^G`: the null space of `a_M → a_{G⁰} → a_{G⁰, θ}`. -/
def arthurRelative : Submodule ℝ V :=
  (LinearMap.range (S.theta.toLinearMap - 1)).comap S.toCenter

/-- A linear map `w` of `a_M` of the kind induced by an element of Arthur's Weyl set
`W(M) = Norm(A_M, G)/M` (§3.1, p. 126): it preserves `a_M^{G⁰}` and acts on `a_{G⁰}` by
`Ad(θ)`. -/
def IsWeylAction (w : V →ₗ[ℝ] V) : Prop :=
  (∀ x ∈ S.relative, w x ∈ S.relative) ∧ ∀ x : S.center, w x = S.theta x

end TwistedLeviSpaces

end Langlands.Stabilization.Conventions
