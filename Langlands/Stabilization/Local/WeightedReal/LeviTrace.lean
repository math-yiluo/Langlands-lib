import Langlands.Stabilization.Local.WeightedReal.SmoothWeightedTrace
import Langlands.Stabilization.Local.WeightedReal.TwistedLeviKernel
import Langlands.Stabilization.Local.WeightedReal.AveragedLeviTest

/-! # Twisted trace comparison on the zero group -/

noncomputable section

open MeasureTheory Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.RealReductive
open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- A closed weight on the inducing space can be transferred through the
compact picture by testing its graph on a dense set of inputs. -/
def LeviTraceStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup) [TopologicalSpace.SeparableSpace σ.Space]
    (ν : P.ComplexDual)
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
      ∀ (χ : R.splitComponent →* ℂˣ) (f : TestFunction R χ) (F : C_c(R.zeroGroup, ℂ)),
        (∀ g : R.zeroGroup, F g = f.val (g : G)) →
        let g := fun m : P.zeroLeviSubgroup => ∫ p, (ω p.1 * ((c : ℝ) : ℂ)) *
          P.inducedLeviTestCoefficient ν F p.1⁻¹ (θ p.1⁻¹) m p.2 ∂dk.prod (μA.prod μN)
        let I := (P.compactSupportInductionAction σ ν μ F).comp (a.op δ)
        (∀ χM, g ∈ TestFunction P.zeroLevi χM) ∧
        ∀ (D : Submodule ℂ σ.Space) (W : D →ₗ[ℂ] σ.Space), IsClosedWeight D W →
        ∀ (T : S →L[ℂ] S), IsTraceClass T →
          Dense {v : S | ∀ᵐ k ∂dk, ∃ h : S.subtypeL (I v) k ∈ D,
            W ⟨S.subtypeL (I v) k, h⟩ = S.subtypeL (T v) k} →
          ∃ V : σ.Space →L[ℂ] σ.Space, IsTraceClass V ∧ operatorTrace T = operatorTrace V ∧
            ∀ x : σ.Space,
              let y := ∫ m, g (P.zeroLeviZeroGroupEquiv m) • σ.action m (U x) ∂μM
              ∃ h : y ∈ D, W ⟨y, h⟩ = V x

end Langlands.Stabilization.Local.WeightedReal
