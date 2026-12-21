import Langlands.Stabilization.Local.WeightedReal.AlmostCompact

/-! # Continuous extension by a height cutoff -/

noncomputable section

open Langlands.Analysis
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Type*} [TopologicalSpace A] [ChartedSpace V A]
  {H : X → A} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)

/-- Inclusion of the full compactly supported test space for a smooth height map. -/
def includeCompactTest : ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] almostCompact E V H where
  toFun f := ⟨f.val, fun b =>
    ⟨(contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        ((b.property.1.comp hH).prodMk_space f.property.1),
       HasCompactSupport.mul_left (f := b.val ∘ H) f.property.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplication by `b ∘ H` on the compactly supported test space. -/
def multiplyByCutoff (b : ManifoldTestFunction 𝓘(ℝ, V) A) :
    Module.End ℂ (ManifoldTestFunction 𝓘(ℝ, E) X) :=
  (LinearMap.proj b).comp ((cutoffFamily E V H).comp (includeCompactTest E V hH))

/-- Extension criterion underlying MW V.1.2. A continuous form on compact tests
extends continuously to almost compact tests precisely when it can be evaluated
after multiplication by one fixed height cutoff. Such an extension is unique. -/
def CutoffExtensionStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]
    (H : X → A) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H) : Prop :=
  letI := testTopology E X
  letI := almostCompactTopology E V H
  Continuous (includeCompactTest E V hH) ∧ DenseRange (includeCompactTest E V hH) ∧
  ∀ ℓ : ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] ℂ, Continuous ℓ →
    ((∃! L : almostCompact E V H →ₗ[ℂ] ℂ, Continuous L ∧ L.comp (includeCompactTest E V hH) = ℓ) ↔
      ∃ b : ManifoldTestFunction 𝓘(ℝ, V) A, ℓ.comp (multiplyByCutoff E V hH b) = ℓ)

end Langlands.Stabilization.Local.WeightedReal
