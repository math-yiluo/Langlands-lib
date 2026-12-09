import Langlands.Representation.RealReductive.InductionRepresentation
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.IntegratedOperator

/-!
# Entire traces of normalized induction

The parameter space for covariant test functions is a translate of the
annihilator of the central split Lie algebra.
-/

namespace Langlands.RealReductive

open Langlands.LinearLieGroup MeasureTheory
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The central split Lie algebra lies in the split part of every parabolic. -/
noncomputable def ParabolicPair.centralSplitInclusion (P : ParabolicPair R) :
    R.lieSplitComponent →ₗ[ℝ] P.splitPart :=
  ((R.lieAlgebra.toSubmodule.subtype).comp R.lieSplitComponent.subtype).codRestrict _ fun H => by
    have h := R.mem_lieSplitComponent_iff_commute.mp H.property
    exact P.mem_splitPart (H.val : 𝔸) H.val.property h.1 fun Y hY _ => (h.2 ⟨Y, hY⟩).eq

/-- Exponents that vanish on the central split Lie algebra. -/
def ParabolicPair.centralSplitAnnihilator (P : ParabolicPair R) : Submodule ℂ P.ComplexDual where
  carrier := {ν | ∀ H, ν (P.centralSplitInclusion H) = 0}
  zero_mem' := fun _ => rfl
  add_mem' {ν η} hν hη H := by
    change ν (P.centralSplitInclusion H) + η (P.centralSplitInclusion H) = 0
    rw [hν H, hη H, add_zero]
  smul_mem' c ν hν H := by
    change c • ν (P.centralSplitInclusion H) = 0
    rw [hν H, smul_zero]

/-- Traces of normalized induction from an irreducible unitary representation of `M`
are entire in the full exponent for ordinary tests and in the central-character
affine space for covariant tests. -/
def InducedTraceHolomorphyStatement (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup),
    σ.IsIrreducible → σ.IsUnitary →
    (∀ (μ : Measure (⊤ : Subgroup G)), μ.IsHaarMeasure →
      ∀ (f : G → ℂ), (letI := moduleNormedRing 𝔸
        letI := moduleNormedAlgebra 𝔸
        letI := R.expChartedSpace
        ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) → HasCompactSupport f →
      ∃ t : P.ComplexDual → ℂ, Differentiable ℂ t ∧
        ∀ ν, HasTraceOn (P.normalizedInductionRep σ ν) (⊤ : Subgroup G) μ f (t ν)) ∧
    (∀ (χ : R.splitComponent →* ℂˣ), Continuous χ →
      ∀ (ν₀ : P.ComplexDual),
        (∀ H : R.lieSplitComponent, Complex.exp (ν₀ (P.centralSplitInclusion H)) =
          (χ ⟨R.exp H.val, ⟨H.val, H.property, rfl⟩⟩ : ℂ)⁻¹) →
      ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
      ∀ f : TestFunction R χ,
      ∃ t : P.centralSplitAnnihilator → ℂ, Differentiable ℂ t ∧
        ∀ η, HasTraceOn (P.normalizedInductionRep σ (ν₀ + η.val))
          R.zeroGroup μ f (t η))

end Langlands.RealReductive
