import Langlands.Representation.RealReductive.Cohomology
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Lefschetz functions for an involution `θ(g) = s(g)⁻¹`

For a linear real reductive group `G ⊆ 𝔸ˣ` and an involution `s` of `𝔸` commuting with `†`
and preserving `G`, the automorphism `θ(g) = s(g)⁻¹` of `G` preserves `K`. For a
finite-dimensional representation `F` of `G` with an operator `θ_F` extending it to
`G ⋊ ⟨θ⟩`, a Haar measure and a neighbourhood `W` of `K`, there is a smooth bi-`K`-finite
`φ` supported in `W` with `tr(ρ(φ) I_ρ) = ep(θ, ρ ⊗ F; I_ρ, θ_F)` for every admissible
representation `ρ` of finite length and every intertwiner `I_ρ` of `ρ` with `ρ ∘ θ`
(Labesse 1991, §7, Proposition 12, for groups of Harish-Chandra's class; for the other
groups of the linear class by reduction to the identity component, as in the paired
Markdown).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura MeasureTheory
open scoped Manifold ContDiff TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Lefschetz functions** (Labesse 1991, Proposition 12, for an involution; that
proposition is printed for groups of Harish-Chandra's class, and for the other groups of the
linear class the statement follows from it for the identity component `G⁰` by averaging the
twisted traces over `K / K⁰`, as the paired Markdown explains; the support in an arbitrary
neighbourhood of `K` is the radius estimate of the multiplier item). Let `s` be an
involution of `𝔸` commuting with `†`, and `θ : G →* G` the automorphism `θ(g) = s(g)⁻¹`, with
complexified differential `dθ`, given on the real Lie algebra by `X ↦ -s(X)`. Let `F` be a
finite-dimensional continuous representation of `G` with Harish-Chandra module `(ρF, dF)`
and `θ_F` an operator with `θ_F F(g) = F(θ g) θ_F` and `θ_F² = 1`, `θ_FK` its restriction to
the Harish-Chandra space; let `μ` be a Haar measure on `G` and `W` a neighbourhood of `K`.
There is a smooth, compactly supported, bi-`K`-finite `φ : G → ℂ` with support in `W` such
that for every admissible Hilbert representation `ρ` whose Harish-Chandra module `(ρK, dρ)`
has finite length, and every bounded `I` with `I ρ(g) = ρ(θ g) I` and `I² = 1`, with
restriction `IK` to the Harish-Chandra space, there is `e` with
`ep(θ, ρ ⊗ F; IK ⊗ θ_FK) = e` (`HasTwistedEulerPoincare`) and `tr(ρ(φ) I) = e`. -/
def LefschetzFunctionStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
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
    ∀ (I : V.Space →L[ℂ] V.Space), (∀ g : G, I ∘L V.action g = V.action (θ g) ∘L I) →
      I ∘L I = ContinuousLinearMap.id ℂ V.Space →
    ∀ (IK : harishChandraSpace R V.toFrechet →ₗ[ℂ] harishChandraSpace R V.toFrechet),
      (∀ x, (IK x : V.toFrechet.Space) = I (x : V.toFrechet.Space)) →
    ∃ e : ℂ, R.HasTwistedEulerPoincare ρK dρ ρF dF dθ (TensorProduct.map IK θFK) e ∧
      HasTwistedTraceOn V.action (⊤ : Subgroup G) μ φ I e

end Langlands.RealReductive
