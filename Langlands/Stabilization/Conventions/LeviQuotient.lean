import Langlands.Stabilization.Conventions.LeviDeterminant

/-! # The fixed space `a_G` of `Ad(θ)` in `a_M`

Arthur, *The endoscopic classification of representations*, §3.1, pp. 125–126, writes
`a_G = a_{G⁰}^θ` for the fixed space of `Ad(θ)` in `a_{G⁰}`; Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, write `𝔞_{G̃}` for the same space (vol. 2, X.5.1,
pp. 1205–1206, where the discrete part uses determinants on `𝔞_M/𝔞_G` and `𝔞_G/𝔞_{G̃}`). This
module defines it in the linear algebra of `Langlands.Stabilization.Conventions.LeviDeterminant`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

universe u

namespace TwistedLeviSpaces

variable {V : Type u} [AddCommGroup V] [Module ℝ V] (S : TwistedLeviSpaces V)

/-- The fixed space `a_G = a_{G⁰}^θ` of `Ad(θ)` in `a_{G⁰}`, seen in `a_M`: Arthur's `a_G` and
Mœglin–Waldspurger's `𝔞_{G̃}`. -/
def fixedSpace : Submodule ℝ V :=
  (LinearMap.ker (S.theta.toLinearMap - 1)).map S.center.subtype

end TwistedLeviSpaces

end Langlands.Stabilization.Conventions
