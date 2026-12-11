import Langlands.Representation.RealReductive.LefschetzFunctionReductionStatement

/-! # Lefschetz functions for scalar infinitesimal characters -/

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura MeasureTheory
open scoped Manifold ContDiff TensorProduct

set_option autoImplicit false

universe u v w w₂

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Casimir multipliers give a single Lefschetz function for the admissible finite-length
representations whose infinitesimal character is scalar. -/
def LefschetzScalarFunctionStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  KFiniteMultiplierStatement.{u, v, w} R →
  TwistedEulerPoincarePrincipleStatement.{u, v, w, w₂} R →
  ∀ (s : AlgebraInvolution ℝ 𝔸), (∀ a, s (R.dagger a) = R.dagger (s a)) →
  ∀ (θ : G →* G), (∀ g, R.toUnits (θ g) = (s.units (R.toUnits g))⁻¹) →
  (∀ D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra, (∀ X, (D X : 𝔸) = -s (X : 𝔸)) →
    ∃ B : R.CasimirForm,
      (∀ X Y, B.form X Y = involutionInvariantForm R.dagger (X : 𝔸) (Y : 𝔸)) ∧
      ∀ X Y, B.form (D X) (D Y) = B.form X Y) →
  ∀ (dθ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
    (∀ X Y : R.lieAlgebra, (Y : 𝔸) = -s (X : 𝔸) →
      dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) →
  ∀ (F : HilbertRepresentation.{v, w₂} G), FiniteDimensional ℂ F.Space →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (θF : F.Space →L[ℂ] F.Space), (∀ g, θF ∘L F.action g = F.action (θ g) ∘L θF) →
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
  ∀ (θFK : harishChandraSpace R F.toFrechet →ₗ[ℂ] harishChandraSpace R F.toFrechet),
    (∀ x, (θFK x : F.toFrechet.Space) = θF (x : F.toFrechet.Space)) →
  ∀ (μ : Measure (⊤ : Subgroup G)), μ.IsHaarMeasure →
  ∀ W ∈ nhdsSet (R.maximalCompact : Set G),
  ∃ φ : G → ℂ,
    (letI := moduleNormedRing 𝔸
     letI := moduleNormedAlgebra 𝔸
     letI := R.expChartedSpace
     ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ φ) ∧
    HasCompactSupport φ ∧ tsupport φ ⊆ W ∧
    (Submodule.span ℂ (Set.range fun p : R.maximalCompact × R.maximalCompact =>
      fun g : G => φ ((p.1 : G) * g * (p.2 : G)))).FG ∧
    ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
    ∀ (ρK : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
      (dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet))
      (h : IsHarishChandraModuleOf R V.toFrechet ρK dρ),
      (GKModule.ofRepresentation V.toFrechet ρK dρ h).HasFiniteLength →
    ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ, HasSpecifiedInfinitesimalCharacter R dρ χ →
    ∀ (I : V.Space →L[ℂ] V.Space), (∀ g, I ∘L V.action g = V.action (θ g) ∘L I) →
      I ∘L I = ContinuousLinearMap.id ℂ V.Space →
    ∀ (IK : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet),
      (∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space)) →
    ∃ e : ℂ, R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (TensorProduct.map IK θFK) e ∧
      HasTwistedTraceOn V.action (⊤ : Subgroup G) μ φ I e

end Langlands.RealReductive
