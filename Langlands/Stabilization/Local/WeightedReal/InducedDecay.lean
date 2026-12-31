import Langlands.Stabilization.Local.WeightedReal.InducedAnalytic
import Langlands.Stabilization.Local.WeightedReal.InducedBlocks
import Langlands.Stabilization.Local.WeightedReal.InducedLocalization

/-! # Uniform decay and the height character for families of normalized inductions -/

noncomputable section

open MeasureTheory Langlands Langlands.Archimedean Langlands.RealReductive Langlands.LinearLieGroup
open Langlands.Analysis Langlands.Analysis.IsotypicBlockTrace Langlands.Geometry.Manifold
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.Algebra.HarishChandra
open Langlands.RealReductive.InfinitesimalBound
open Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight
open scoped ContDiff Manifold RealInnerProductSpace NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z r s e b i

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option maxHeartbeats 2400000 in
/-- Construction from analytic chamber maps, with joint rapid estimates from polynomial
block bounds and parameter control. Compatible height shifts give localization. -/
def InducedDecayStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) [TopologicalSpace X]
    (A : Type e) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] (ι : Type i) : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : ι → HilbertRepresentation.{v,z} P.zeroLeviSubgroup),
    (∀ t, (σ t).IsUnitary) → (∀ t, IsAdmissibleFinite P.zeroLevi (σ t)) →
  ∀ (B : TwistedSpace G X) (hB : B.IsTopological) (δ : X) (ω₀ : G →* ℂ)
    (V : ∀ t, (σ t).Space ≃ₗᵢ[ℂ] (σ t).Space), UnitaryCharacter ω₀ →
  ∀ (μ : Measure G) [μ.IsHaarMeasure]
    {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
  ∀ ν : ι → StrongDual ℝ a → P.ComplexDual, (∀ t, AnalyticOnNhd ℝ (ν t) Set.univ) →
    (∀ t y, CompatibleInductionTwist P (σ t) (ν t y) (B.continuousAd hB δ) ω₀ (V t)) →
  ∀ (x₀ : ι → StrongDual ℝ a) (x : A →ₗ[ℝ] StrongDual ℝ a),
    let ξ := fun t v => x₀ t + x v
    let η := fun t v => ν t (ξ t v)
    (∀ t v h, (η t v h).re = 0) →
  ∀ (l : ℕ) (Y : Module.Basis (Fin l) ℝ R.lieAlgebra) (s₀ : Fin l → ℝ), IsAdapted Y s₀ →
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.lieGroup (minSmoothness ℝ 3)
    letI := R.t2Space
    letI := R.secondCountableTopology
    letI := testTopology R.lieAlgebra G
    let Test := ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G
    let K := R.maximalCompact
    let π := fun t => P.normalizedInduction (σ t) 0
    let F : ∀ t, Submodule ℂ (π t).Space :=
      fun t => kFiniteVectors (π t).toFrechet.linearRepresentation K
    let ρ : ∀ t, Representation ℂ K (F t) :=
      fun t => FiniteVectors.representation ((π t).toFrechet.linearRepresentation.comp K.subtype)
    let π' := fun t v => commonInduction P (σ t) (η t v)
    let Z := fun t => SmoothVectorManifold.envelopingAction 𝓘(ℝ, R.lieAlgebra) (π t).action
      (R.expChartEnvelopingEquiv (1 - R.casimir Y (kWeight s₀)))
    ∃ (τ : ∀ t v, TwistedAction B ω₀ (π' t v)) (T : ∀ t, (π t).Space →L[ℂ] (π t).Space),
      (∀ t, Isometry (T t)) ∧ (∀ t v, (τ t v).op δ = T t) ∧
      (∀ t v (f : C(K, (σ t).Space)) (hf : P.IsCompactCovariant (σ t) f),
        ∃ (f' : C(K, (σ t).Space)) (hf' : P.IsCompactCovariant (σ t) f'),
          T t (P.compactPictureVector 0 hf) = P.compactPictureVector 0 hf' ∧
          ∀ g, P.compactExtension (σ t) (η t v) f' (B.ad δ g) =
            (ω₀ g)⁻¹ • V t (P.compactExtension (σ t) (η t v) f g)) ∧
      let U := fun t v f => (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra)
        (π' t v).action (π' t v).continuous_action μ f).comp (T t)
      ∃ (had : ∀ t, IsAdmissibleLC (π t).action K)
        (ss : ∀ t, IsSemisimpleModule (MonoidAlgebra ℂ K) (ρ t).asModule),
        let j := fun t => Submodule.inclusion (R.compactFinite_le_smoothVectors (π t) (had t))
        letI := ss
        let I := fun t => KFiniteDual.Block (ρ t)
        let p := fun t (i : I t) => KFiniteDual.proj i
        ∃ hp : ∀ t, IsBlockFamily (ρ t) (p t),
          letI := fun t => (hp t).fin
          ∃ (ℓ : ∀ t i, (π t).Space →L[ℂ] (p t i).range) (c : ∀ t, I t → ℝ),
            (∀ t i (u : F t), (ℓ t i u).val = p t i u) ∧ (∀ t i, 1 ≤ c t i) ∧
            (∀ t i (u : (p t i).range), Z t (j t u.val) = (c t i : ℂ) • j t u.val) ∧
          ∀ D : Finset E, D ⊆ Φ → (∀ α ∈ D, restrictedRoot a α ≠ 0) →
          ∀ r₁ r₂ : ι → E → ℂ → ℂ, (∀ t, ∀ α ∈ D, IsOppositePair (r₁ t α) (r₂ t α)) →
          ∀ {J : ∀ t, I t → Finset E → Type s} [∀ t i S, NormedAddCommGroup (J t i S)]
            [∀ t i S, InnerProductSpace ℂ (J t i S)]
            (N : ∀ t i S, StrongDual ℝ a → (p t i).range ≃ₗᵢ[ℂ] J t i S),
            (∀ t i, RankOneTransitions (H := ↥(p t i).range) Φ a (N t i)) →
            (∀ t i, ∀ S ∈ parabolics Φ a, ∀ u, AnalyticOnNhd ℝ (fun y => N t i S y u) Set.univ) →
          let M := fun t v i => continuedWeight (H := ↥(p t i).range) Φ a D (r₁ t) (r₂ t)
            (N t i) (ξ t v)
          ∀ (n : ℕ) (C : ι → ℝ) (L : ι → A → ℝ),
            (∀ t, HasKTypeMultiplicityBound P.zeroLevi (σ t) (C t)) →
            (∀ t v, 0 ≤ L t v) → (∀ t v i, ‖M t v i‖ ≤ L t v * c t i ^ n) →
          ∀ (H : LieSubalgebra ℂ R.complexLieAlgebra), IsSplitCartan H →
          ∀ (q : Seminorm ℂ (H →ₗ[ℂ] ℂ)) (Λ : ι → A → H →ₗ[ℂ] ℂ)
            (χ : ι → A → R.envelopingCenter →ₐ[ℂ] ℂ),
            (∀ t v, HasSpecifiedInfinitesimalCharacter R
              (harishChandraLieAction R (π' t v).toFrechet) (χ t v)) →
            (∀ t v, IsHarishChandraParameter H (Λ t v) (χ t v)) →
          ∀ (m : ι → ℝ≥0) (b : ℝ), 0 < b →
            (∀ t v, 1 + (m t : ℝ) + ‖v‖ ≤ b * (1 + q (Λ t v))) →
            (∃ (d : ℕ) (a₀ : ℝ), ∀ t v, L t v * max (C t) 0 ≤ a₀ * (1 + (m t : ℝ) + ‖v‖) ^ d) →
          ∃ (Δ : ∀ t, A → Submodule ℂ (π t).Space) (W : ∀ t v, Δ t v →ₗ[ℂ] (π t).Space)
            (φ : ι → A → Test →ₗ[ℂ] ℂ),
            (∀ t v, IsClosedWeight (Δ t v) (W t v) ∧ F t ≤ Δ t v ∧ ∀ y z : (π t).Space,
              (∃ h : y ∈ Δ t v, W t v ⟨y, h⟩ = z) ↔ ∀ i, ℓ t i z = M t v i (ℓ t i y)) ∧
            (∀ t v f, IsWeightedTraceValue (Δ t v) (W t v) (U t v f) (φ t v f)) ∧
            (∀ t v, Continuous (φ t v)) ∧ (∀ t f, Continuous (fun v => φ t v f)) ∧
            (∀ k : ℕ, ∃ α : Seminorm ℂ Test, Continuous α ∧ ∀ t f v,
              ‖φ t v f‖ * (1 + (m t : ℝ)) ^ k * (1 + ‖v‖) ^ k ≤ α f) ∧
            (∀ t f, Integrable (fun v => φ t v f)) ∧
            (∀ k : ℕ, ∃ β : Seminorm ℂ Test, Continuous β ∧ ∀ t f,
              (∫ v, ‖φ t v f‖) * (1 + (m t : ℝ)) ^ k ≤ β f ∧
              ∀ X, ‖heightCoefficient (fun v => φ t v f) X‖ * (1 + (m t : ℝ)) ^ k ≤ β f) ∧
            ∀ t, (∀ i, ∃ S ∈ parabolics Φ a, ∀ y, N t i S y = N t i S 0) →
            ∀ {B₀ : Type b} [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
              (h : G → B₀) (p₀ : A →L[ℝ] B₀) (Y₀ : P.splitPart → A) (o : B₀) (q₀ : E → A),
              (∀ g k, h (g * k) = h g + h k) → (∀ g ∈ R.zeroGroup, h g = 0) →
              (∀ u, p₀ (Y₀ u) = h (P.splitPartExp u)) →
              (∀ v u y, η t (v + u) y = η t v y + Complex.I * ((2 * Real.pi * ⟪u, Y₀ y⟫ : ℝ) : ℂ)) →
              (∀ α ∈ Φ, p₀ (q₀ α) = 0) → (∀ u, ∀ α ∈ Φ, x u (restrictedRoot a α) = ⟪u, q₀ α⟫) →
              let h' := fun g => h g + o
              let p' := fun X => p₀ X + o
              ∀ hh : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, B₀) ∞ h',
                SpectralModulation R.lieAlgebra h' p' (φ t) ∧
                  HasHeightCharacter R.lieAlgebra h' hh p' (φ t)

end Langlands.Stabilization.Local.WeightedReal
