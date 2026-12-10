import Langlands.Representation.RealReductive.KFiniteMultiplierStatement
import Langlands.Representation.RealReductive.LefschetzFunctionStatement
import Langlands.Representation.RealReductive.TwistedEulerPoincarePrincipleStatement

/-!
# Lefschetz functions from Casimir multipliers

The Casimir multipliers of `KFiniteMultiplierStatement`, applied to the Lefschetz measure of
`TwistedEulerPoincarePrincipleStatement`, give the Lefschetz functions of
`LefschetzFunctionStatement`. This file states that implication.
-/

noncomputable section

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Lefschetz functions from the multipliers** (design item S11.0d). If the Casimir
multipliers exist (`KFiniteMultiplierStatement`) and the twisted Euler–Poincaré principle holds
(`TwistedEulerPoincarePrincipleStatement`), then `LefschetzFunctionStatement` holds: for the
involution `θ(g) = s(g)⁻¹`, `(F, θ_F)`, a Haar measure and a neighbourhood `W` of `K`, there is
a smooth bi-`K`-finite `φ` supported in `W` with `tr(π(φ) I) = ep(θ, π ⊗ F; I, θ_F)` for every
admissible `π` of finite length and every intertwiner `I` of `π` with `π ∘ θ`, `I² = 1`. -/
def LefschetzFunctionReductionStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  KFiniteMultiplierStatement.{u, v, w} R →
    TwistedEulerPoincarePrincipleStatement.{u, v, w, w₂} R →
    LefschetzFunctionStatement.{u, v, w, w₂} R

end Langlands.RealReductive
