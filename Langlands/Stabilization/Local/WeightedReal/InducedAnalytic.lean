import Langlands.Stabilization.Local.WeightedReal.CommonTwist
import Langlands.Stabilization.Local.WeightedReal.InductionFinite
import Langlands.Stabilization.Local.WeightedReal.InducedMultiplicity
import Langlands.Stabilization.Local.WeightedReal.ContinuedWeight
import Langlands.Stabilization.Local.WeightedReal.ClosedBlockWeight

/-! # Real-analytic twisted weighted traces on left compact-finite tests -/

noncomputable section

open MeasureTheory Langlands Langlands.Archimedean Langlands.RealReductive Langlands.LinearLieGroup
open Langlands.Analysis.IsotypicBlockTrace Langlands.Endoscopy Langlands.Endoscopy.Archimedean
open Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization BanachWeight
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z r s

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Variation of the twisted trace built from the continued blocks. Each left
compact-finite test needs only finitely many compact types for the whole family. -/
def InducedAnalyticStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup),
    σ.IsUnitary → IsAdmissibleFinite P.zeroLevi σ →
    ∀ (B : TwistedSpace G X) (hB : B.IsTopological) (δ : X) (χ : G →* ℂ)
      (V : σ.Space ≃ₗᵢ[ℂ] σ.Space), UnitaryCharacter χ →
    ∀ (μ : Measure G) [μ.IsHaarMeasure]
      {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ ν : StrongDual ℝ a → P.ComplexDual, AnalyticOnNhd ℝ ν Set.univ →
      (∀ x, CompatibleInductionTwist P σ (ν x) (B.continuousAd hB δ) χ V) →
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.t2Space
    letI := R.secondCountableTopology
    let K := R.maximalCompact
    let π := P.normalizedInduction σ 0
    let F : Submodule ℂ π.Space := kFiniteVectors π.toFrechet.linearRepresentation K
    let ρ : Representation ℂ K F := FiniteVectors.representation
      (π.toFrechet.linearRepresentation.comp K.subtype)
    let L := compactFiniteTests R.lieAlgebra (fun (k : K) (g : G) => (k : G)⁻¹ * g)
    let π' := fun x => commonInduction P σ (ν x)
    ∃ (τ : ∀ x, TwistedAction B χ (π' x)) (T : π.Space →L[ℂ] π.Space),
      Isometry T ∧ (∀ x, (τ x).op δ = T) ∧
      (∀ x (f : C(K, σ.Space)) (hf : P.IsCompactCovariant σ f),
        ∃ (f' : C(K, σ.Space)) (hf' : P.IsCompactCovariant σ f'),
          T (P.compactPictureVector 0 hf) = P.compactPictureVector 0 hf' ∧
          ∀ g, P.compactExtension σ (ν x) f' (B.ad δ g) =
            (χ g)⁻¹ • V (P.compactExtension σ (ν x) f g)) ∧
      let U := fun x (f : L) => (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra)
        (π' x).action (π' x).continuous_action μ f.val).comp ((τ x).op δ)
      ∃ ss : IsSemisimpleModule (MonoidAlgebra ℂ K) ρ.asModule,
        letI := ss
        let I := KFiniteDual.Block ρ
        let p := fun i : I => KFiniteDual.proj i
        ∃ hp : IsBlockFamily ρ p,
          letI := hp.fin
          ∃ ℓ : ∀ i, π.Space →L[ℂ] (p i).range, (∀ i (x : F), (ℓ i x).val = p i x) ∧
          ∃ support : L → Finset I,
            (∀ f i, i ∉ support f → ∀ x y, ℓ i (U x f y) = 0) ∧
          ∀ A : Finset E, A ⊆ Φ → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
          ∀ r₁ r₂ : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r₁ α) (r₂ α)) →
          ∀ {J : I → Finset E → Type s} [∀ i S, NormedAddCommGroup (J i S)]
            [∀ i S, InnerProductSpace ℂ (J i S)]
            (N : ∀ i S, StrongDual ℝ a → (p i).range ≃ₗᵢ[ℂ] J i S),
            (∀ i, RankOneTransitions (H := ↥(p i).range) Φ a (N i)) →
            (∀ i, ∀ S ∈ parabolics Φ a, ∀ u, AnalyticOnNhd ℝ (fun x => N i S x u) Set.univ) →
          let M := fun x i => continuedWeight (H := ↥(p i).range) Φ a A r₁ r₂ (N i) x
          ∃ (D : StrongDual ℝ a → Submodule ℂ π.Space) (W : ∀ x, D x →ₗ[ℂ] π.Space),
            (∀ x, IsClosedWeight (D x) (W x) ∧ F ≤ D x ∧ ∀ y z : π.Space,
              (∃ h : y ∈ D x, W x ⟨y, h⟩ = z) ↔ ∀ i, ℓ i z = M x i (ℓ i y)) ∧
            ∀ f : L, let j := fun x => ∑ i ∈ support f,
              weightedBlock (V := ↥(p i).range) (M x i) (actionOnType _ (ℓ i) (U x f))
            AnalyticOnNhd ℝ j Set.univ ∧ ∀ x, IsWeightedTraceValue (D x) (W x) (U x f) (j x)

end Langlands.Stabilization.Local.WeightedReal
