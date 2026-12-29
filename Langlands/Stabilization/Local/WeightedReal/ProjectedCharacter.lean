import Langlands.Stabilization.Local.WeightedReal.InductionShift
import Langlands.Stabilization.Local.WeightedReal.CentralWeight
import Langlands.Stabilization.Local.WeightedReal.SpectralBounds
import Langlands.Stabilization.Local.WeightedReal.HeightLocalization

/-! # Projected height localization of a twisted induced weighted character -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.RealReductive
open Langlands.Analysis.OperatorIdeals Langlands.GMFamily
open Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers
open scoped ContDiff Manifold SchwartzMap RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z b r i j k

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Localization and extension from the trace equations of normalized induction,
with one fixed chamber on each type and an affine height origin. -/
def ProjectedCharacterStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (A : Type z) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Type b) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : A → P.ComplexDual)
    (H : G → B) (p : A →L[ℝ] B) (Y : P.splitPart → A) (o : B),
    (∀ g h, H (g * h) = H g + H h) → (∀ g ∈ R.zeroGroup, H g = 0) →
    (∀ t, p (Y t) = H (P.splitPartExp t)) →
    (∀ v u t, ν (v + u) t = ν v t + Complex.I * ((2 * Real.pi * ⟪u, Y t⟫ : ℝ) : ℂ)) →
    let π := fun v => P.normalizedInduction σ (ν v)
    let V := (π 0).Space
    let e : ∀ v, (π v).Space ≃ₗᵢ[ℂ] V := fun v =>
      LinearIsometryEquiv.ofEq _ _ (P.normalizedInductionSpace_eq σ (ν v) (ν 0))
    ∀ (θ : G ≃ₜ* G) (χ : G →* ℂ) (U : σ.Space →L[ℂ] σ.Space)
      (T : ∀ v, (π v).Space →L[ℂ] (π v).Space),
      (∀ l : R.maximalCompact, θ.symm l ∈ R.maximalCompact) →
      (∀ v, TransformsSections P σ (ν v) θ χ U (T v)) →
    ∀ {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (Φ : Finset E) (a : Submodule ℝ E) (D : Finset E) (r₁ r₂ : E → ℂ → ℂ),
      IsRootSet Φ → D ⊆ Φ →
    ∀ (x₀ : StrongDual ℝ a) (x : A →ₗ[ℝ] StrongDual ℝ a) (q : E → A),
      (∀ α ∈ Φ, p (q α) = 0) → (∀ u, ∀ α ∈ Φ, x u (restrictedRoot a α) = ⟪u, q α⟫) →
    ∀ {I : Type i} {F : I → Type j} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
      (ℓ : ∀ i, V →L[ℂ] F i), (∀ y z, (∀ i, ℓ i y = ℓ i z) → y = z) →
    ∀ {K : I → Finset E → Type k} [∀ i S, NormedAddCommGroup (K i S)]
      [∀ i S, InnerProductSpace ℂ (K i S)] (N : ∀ i S, StrongDual ℝ a → F i ≃ₗᵢ[ℂ] K i S),
      (∀ i, RankOneTransitions Φ a (N i)) →
      (∀ i, ∃ S ∈ parabolics Φ a, ∀ y, N i S y = N i S 0) →
    ∀ (μ : Measure G) [μ.IsHaarMeasure],
      letI := moduleNormedRing 𝔸
      letI := moduleNormedAlgebra 𝔸
      letI := R.expChartedSpace
      letI := R.lieGroup ∞
      letI := R.t2Space
      letI := R.secondCountableTopology
      letI := testTopology R.lieAlgebra G
      let H' := fun g => H g + o
      let p' := fun X => p X + o
      letI := almostCompactTopology R.lieAlgebra B H'
      let Test := ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G
      ∀ (hH : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, B) ∞ H') (J : Test →ₗ[ℂ] 𝓢(A, ℂ)),
        (∀ v, Continuous (fun f => J f v)) →
        (∀ v f, ∃ Z : (π v).Space →L[ℂ] (π v).Space, IsTraceClass Z ∧ J f v = operatorTrace Z ∧
          ∀ y i, ℓ i (e v (Z y)) = continuedWeight Φ a D r₁ r₂ (N i) (x₀ + x v)
            (ℓ i (e v (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) (π v).action
              (π v).continuous_action μ f (T v y))))) →
        HeightModulation R.lieAlgebra H' p' J ∧
        (∀ X, Continuous (fun f => heightCoefficient (J f) X)) ∧
        (∀ f g : Test, ∀ b : B → ℂ, ContDiff ℝ ∞ b → (∀ y, g.val y = b (H' y) * f.val y) →
          ∀ X, heightCoefficient (J g) X = b (p' X) * heightCoefficient (J f) X) ∧
        (∀ f, Set.MapsTo p' (tsupport (heightCoefficient (J f))) (H' '' tsupport f.val)) ∧
        ∀ X, ∃ L : almostCompact R.lieAlgebra B H' →ₗ[ℂ] ℂ, Continuous L ∧
          (∀ f, L (includeCompactTest R.lieAlgebra B hH f) = heightCoefficient (J f) X) ∧
          (∀ g b, heightCoefficient (J (cutoffFamily R.lieAlgebra B H' g b)) X = b.val (p' X) * L g) ∧
          ∀ L' : almostCompact R.lieAlgebra B H' →ₗ[ℂ] ℂ, Continuous L' →
            (∀ f, L' (includeCompactTest R.lieAlgebra B hH f) = heightCoefficient (J f) X) → L' = L

end Langlands.Stabilization.Local.WeightedReal
