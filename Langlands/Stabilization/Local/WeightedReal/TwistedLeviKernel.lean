import Langlands.Stabilization.Local.WeightedReal.TwistedInduction
import Langlands.Representation.RealReductive.InducedCompactPictureLeviZeroExtension

/-! # Normalized induction and a twisted Levi test on the zero group -/

noncomputable section

open MeasureTheory Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.RealReductive
open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The twisted action of a compactly supported continuous test on the zero
group has a continuous kernel in the compact model. The integrated diagonal
acts through a compactly supported Levi test with the same Haar scalar. -/
def TwistedLeviKernelStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (B : TwistedSpace G X) (hB : B.IsTopological) (δ : X)
    (ω : G →* ℂ) (U : σ.Space ≃ₗᵢ[ℂ] σ.Space),
    σ.IsUnitary → UnitaryCharacter ω → CompatibleInductionTwist P σ ν (B.continuousAd hB δ) ω U →
    ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
      [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
      [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
      [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
      (μM : Measure P.zeroLevi.zeroGroup) (μA : Measure P.splitPartSlice)
      (μN : Measure P.nilradicalSubgroup) (μ : Measure R.zeroGroup)
      [μM.IsHaarMeasure] [μA.IsHaarMeasure] [μN.IsHaarMeasure] [μ.IsHaarMeasure],
    letI := R.secondCountableTopology
    letI : SecondCountableTopology R.maximalCompact :=
      TopologicalSpace.Subtype.secondCountableTopology (R.maximalCompact : Set G)
    let S := P.normalizedInductionSpace σ ν
    let dk := R.maximalCompactHaar
    ∃ (a : TwistedAction B ω (P.normalizedInduction σ ν))
      (θ : R.maximalCompact ≃ₜ* R.maximalCompact) (c : ℝ≥0),
      Isometry (a.op δ) ∧ (∀ k, (θ k : G) = B.ad δ k) ∧ 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul
        (((P.leviSliceProductMeasure μM μA).prod μN).prod dk) ∧
      ∀ f : C_c(R.zeroGroup, ℂ),
        ∃ (A : C(R.maximalCompact × R.maximalCompact, σ.Space →L[ℂ] σ.Space))
          (F : C_c(P.zeroLevi.zeroGroup, ℂ)),
          (∀ k l x, A (k, l) x = (ω l)⁻¹ • (((c : ℝ) : ℂ) •
            P.inducedLeviKernel μM μA μN σ ν f (k, θ l) (U x))) ∧
          continuousOperatorKernel dk A =
            (S.subtypeL.comp ((P.compactSupportInductionAction σ ν μ f).comp (a.op δ))).comp
              S.orthogonalProjectionOnto ∧
          (∀ m, F m = ∫ k, ω k * (((c : ℝ) : ℂ) *
            P.inducedLeviTest μA μN ν f k⁻¹ (θ k⁻¹) (P.zeroLeviZeroGroupEquiv m)) ∂dk) ∧
          (∀ x, (∫ k, A (k, k) ∂dk) x = ∫ m, F m • σ.action m (U x) ∂μM)

end Langlands.Stabilization.Local.WeightedReal
