import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.EulerPoincareMeasure
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# The twisted Euler–Poincaré principle

For an involution `θ(g) = s(g)⁻¹` of `G`, a finite-dimensional representation `F` of
`G ⋊ ⟨θ⟩` and an admissible representation `π` of finite length with an intertwiner `I` of
`π` and `π ∘ θ`, the operator `∫_K tr(θ_F F(k)) det(1 − Ad(k⁻¹) dθ | 𝔭_ℂ) π(k) I dk` is trace
class with trace the twisted Euler–Poincaré number of `π ⊗ F` (Labesse 1991, Proposition 12
and its proof). As `θ` is an involution, `dθ` is the differential of `θ⁻¹`, the map applied to
the arguments of cochains in `HasTwistedEulerPoincare`.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura MeasureTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The twisted Euler–Poincaré principle** (Labesse 1991, Proposition 12 and its proof,
pp. 615–616; Clozel 1991, proof of Proposition 3.7, pp. 114–115). Let `s`, `θ(g) = s(g)⁻¹`, `dθ`, `F`, `(ρF, dF)`,
`θ_F` and `θ_FK` be as in `LefschetzFunctionStatement`. For every admissible Hilbert
representation `π` whose Harish-Chandra module `(ρK, dρ)` has finite length and every bounded
`I` with `I π(g) = π(θ g) I` and `I² = 1`, with restriction `IK` to the Harish-Chandra space,
there is `e` with `ep(θ, π ⊗ F; IK ⊗ θ_FK) = e` (`HasTwistedEulerPoincare`) such that the
operator `∫_K tr(θ_F F(k)) det(1 − Ad(k⁻¹) dθ | 𝔭_ℂ) π(k) I dk` (`dk` the Haar measure of mass
one of `K`) is trace class with trace `e`. -/
def TwistedEulerPoincarePrincipleStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (s : AlgebraInvolution ℝ 𝔸), (∀ a : 𝔸, s (R.dagger a) = R.dagger (s a)) →
  ∀ (θ : G →* G), (∀ g : G, R.toUnits (θ g) = (s.units (R.toUnits g))⁻¹) →
  ∀ (dθ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
    (∀ X Y : R.lieAlgebra, (Y : 𝔸) = -s (X : 𝔸) →
      dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) →
  ∀ (F : HilbertRepresentation.{v, w₂} G), FiniteDimensional ℂ F.Space →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (θF : F.Space →L[ℂ] F.Space), (∀ g : G, θF ∘L F.action g = F.action (θ g) ∘L θF) →
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
  ∀ (θFK : harishChandraSpace R F.toFrechet →ₗ[ℂ] harishChandraSpace R F.toFrechet),
    (∀ x, (θFK x : F.toFrechet.Space) = θF (x : F.toFrechet.Space)) →
  ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
  ∀ (ρK : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
    (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
    (h : IsHarishChandraModuleOf R V.toFrechet ρK dρ),
    (GKModule.ofRepresentation V.toFrechet ρK dρ h).HasFiniteLength →
  ∀ (I : V.Space →L[ℂ] V.Space), (∀ g : G, I ∘L V.action g = V.action (θ g) ∘L I) →
    I ∘L I = ContinuousLinearMap.id ℂ V.Space →
  ∀ (IK : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet),
    (∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space)) →
  ∃ e : ℂ, R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (TensorProduct.map IK θFK) e ∧
    HasTwistedTraceOn V.action R.maximalCompact R.maximalCompactHaar
      (R.lefschetzDensity F θF dθ) I e

end Langlands.RealReductive
