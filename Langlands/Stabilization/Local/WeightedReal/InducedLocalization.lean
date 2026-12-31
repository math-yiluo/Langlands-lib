import Langlands.Stabilization.Local.WeightedReal.ProjectedCharacter
import Langlands.Stabilization.Local.WeightedReal.CommonTwist
import Langlands.Stabilization.Local.WeightedReal.WeightedDecay
import Langlands.Stabilization.Local.WeightedReal.RapidLocalization

/-! # The height distribution from a common compact picture -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.RealReductive
open Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers
open scoped ContDiff Manifold RealInnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z b r i j k

/-- Fourier pairings, smoothness, projected support and the unique continuous
extension to almost compact tests for a spectral family of distributions. -/
def HasHeightCharacter
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (H : M → B) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ H) (p : A → B)
    (J : A → ManifoldTestFunction 𝓘(ℝ, E) M →ₗ[ℂ] ℂ) : Prop :=
  letI := testTopology E M
  letI := almostCompactTopology E B H
  let Test := ManifoldTestFunction 𝓘(ℝ, E) M
  let j := fun f v => J v f
  let F := fun f => heightCoefficient (j f)
  (∀ f, Integrable (j f) ∧ ContDiff ℝ ∞ (F f)) ∧
  (∀ f (b : A → ℂ), Integrable b →
    Integrable (fun X => F f X * b X) ∧ Integrable (fun v => j f v * heightHat b (-v)) ∧
    heightPairing (j f) b = (∫ v, j f v * heightHat b (-v)) ∧
    Integrable (fun X => F f X * conj (b X)) ∧ Integrable (fun v => j f v * conj (heightHat b v)) ∧
    heightPairing (j f) (fun X => conj (b X)) = (∫ v, j f v * conj (heightHat b v))) ∧
  (∀ X, Continuous (fun f => F f X)) ∧
  (∀ f g : Test, ∀ b : B → ℂ, ContDiff ℝ ∞ b → (∀ y, g.val y = b (H y) * f.val y) →
    ∀ X, F g X = b (p X) * F f X) ∧
  (∀ f, Set.MapsTo p (tsupport (F f)) (H '' tsupport f.val)) ∧
  ∃ L : A → almostCompact E B H →ₗ[ℂ] ℂ, (∀ X, Continuous (L X)) ∧
    (∀ g, ContDiff ℝ ∞ (fun X => L X g)) ∧
    (∀ X f, L X (includeCompactTest E B hH f) = F f X) ∧
    (∀ X g b, F (cutoffFamily E B H g b) X = b.val (p X) * L X g) ∧
    ∀ X (L' : almostCompact E B H →ₗ[ℂ] ℂ), Continuous L' →
      (∀ f, L' (includeCompactTest E B hH f) = F f X) → L' = L X

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- For induction in the common picture, the graph of the continued blocks
forces the modulation law. Rapid decay of values suffices for localization. -/
def InducedLocalizationStatement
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
    let π := fun v => commonInduction P σ (ν v)
    let V := P.normalizedInductionSpace σ 0
    ∀ {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (Φ : Finset E) (a : Submodule ℝ E) (D : Finset E) (r₁ r₂ : E → ℂ → ℂ),
      IsRootSet Φ → D ⊆ Φ →
    ∀ (x₀ : StrongDual ℝ a) (x : A →ₗ[ℝ] StrongDual ℝ a) (q : E → A),
      (∀ α ∈ Φ, p (q α) = 0) → (∀ u, ∀ α ∈ Φ, x u (restrictedRoot a α) = ⟪u, q α⟫) →
    ∀ {I : Type i} {F : I → Type j} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
      (ℓ : ∀ i, V →L[ℂ] F i),
    ∀ {K : I → Finset E → Type k} [∀ i S, NormedAddCommGroup (K i S)]
      [∀ i S, InnerProductSpace ℂ (K i S)] (N : ∀ i S, StrongDual ℝ a → F i ≃ₗᵢ[ℂ] K i S),
      (∀ i, RankOneTransitions Φ a (N i)) →
      (∀ i, ∃ S ∈ parabolics Φ a, ∀ y, N i S y = N i S 0) →
    ∀ (T : V →L[ℂ] V) (Δ : A → Submodule ℂ V) (W : ∀ v, Δ v →ₗ[ℂ] V),
      (∀ v y z, (∃ h : y ∈ Δ v, W v ⟨y, h⟩ = z) ↔
        ∀ i, ℓ i z = continuedWeight Φ a D r₁ r₂ (N i) (x₀ + x v) (ℓ i y)) →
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
      let Test := ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G
      ∀ (hH : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, B) ∞ H') (J : A → Test →ₗ[ℂ] ℂ),
        (∀ v, Continuous (J v)) → (∀ f, Continuous (fun v => J v f)) →
        (∀ f (n : ℕ), ∃ C : ℝ, ∀ v, ‖J v f‖ * (1 + ‖v‖) ^ n ≤ C) →
        (∀ v f, IsWeightedTraceValue (Δ v) (W v)
          ((integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) (π v).action
            (π v).continuous_action μ f).comp T) (J v f)) →
        SpectralModulation R.lieAlgebra H' p' J ∧ HasHeightCharacter R.lieAlgebra H' hH p' J

end Langlands.Stabilization.Local.WeightedReal
