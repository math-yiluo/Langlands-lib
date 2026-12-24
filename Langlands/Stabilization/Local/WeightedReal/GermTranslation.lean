import Langlands.Stabilization.Local.WeightedReal.GermDetermination
import Langlands.Endoscopy.GeometricTransfer.ArchTestFamily

/-! # Translating the top term of a real logarithmic expansion -/

noncomputable section

open Langlands.Endoscopy.GeometricTransfer ArchTest
open scoped TensorProduct Manifold ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v w t s r

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type w} [TopologicalSpace G] [ChartedSpace V G] [Group G]
  {B : Type t} [TopologicalSpace B] {p : G → B}

/-- Right translations commute with the differential operators of `ArchTest`.
For a central element this is also pullback by left translation. -/
def TranslationStable (A : Space 𝓘(ℝ, V) G p) : Prop :=
  ∀ (z : G) (f : A.tests), (fun x => f.val (x * z)) ∈ A.tests

def translateTest {A : Space 𝓘(ℝ, V) G p} (h : TranslationStable A) (z : G) (f : A.tests) :
    A.tests := ⟨_, h z f⟩

/-- Detection after passing from tests to a quotient such as `I` or `SI`,
in fixed Haar coordinates. -/
def TranslatedDetection {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) [LieGroup 𝓘(ℝ, V) ∞ G]
    {A : Space 𝓘(ℝ, V) G p} (h : TranslationStable A) (b : a → G) : Prop :=
  ∀ (X : Type r) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (π : A.tests →ₗ[ℂ] X), Continuous[A.topology, _] π → Function.Surjective π →
    ∀ (D : Submodule ℂ (X →L[ℂ] ℂ)) (z z' : logFunctions R a ⊗[ℂ] D),
      toTensorGerm R a D z = toTensorGerm R a D z' ↔
        ∀ f : A.tests, WeaklyEquivalent R a
          (fun H => (evalLift R a D H z).val (π (translateTest h (b H.val) f)))
          (fun H => (evalLift R a D H z').val (π (translateTest h (b H.val) f)))

/-- MW V.6.2–6.4. Detect equality of tensor germs by evaluation on translated
compact tests, including tests with a prescribed auxiliary character. -/
def GermTranslationStatement {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E)
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Type w) [TopologicalSpace G] [ChartedSpace V G] [Group G] [LieGroup 𝓘(ℝ, V) ∞ G] : Prop :=
  TranslationStable (source 𝓘(ℝ, V) G) ∧
  ∀ (B : Type t) [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (p : G →* B), Continuous p →
    (∀ (C : Type s) [Group C] (i : C →* G) (χ : C →* ℂˣ),
      TranslationStable (auxiliary 𝓘(ℝ, V) p i χ)) ∧
    ∀ (A : Space 𝓘(ℝ, V) G p) (h : TranslationStable A)
      (b : a → G), ContMDiff 𝓘(ℝ, a) 𝓘(ℝ, V) ∞ b → b 0 = 1 →
      (∀ H x, Commute (b H) x) →
      (∀ (H : a) (f : A.tests) (x : G), (translateTest h (b H) f).val x = f.val (b H * x)) ∧
      (∀ (d : A.tests →ₗ[ℂ] ℂ), Continuous[A.topology, _] d → ∀ f : A.tests,
        WeaklyEquivalent R a (fun H => d (translateTest h (b H.val) f)) (fun _ => d f)) ∧
      TranslatedDetection.{u,v,w,t,r} R a h b

end Langlands.Stabilization.Local.WeightedReal.LogGerms
