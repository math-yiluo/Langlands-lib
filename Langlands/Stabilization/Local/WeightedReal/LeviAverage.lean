import Langlands.Stabilization.Local.WeightedReal.LeviHaar
import Langlands.Stabilization.Local.WeightedReal.LeviModulus

/-! # The averaged compact kernel as a split average of the normalized constant term -/

noncomputable section

open MeasureTheory Langlands.RealReductive Langlands.Endoscopy
open Langlands.TraceFormula.Local.ConstantTerm
open scoped NNReal CompactlySupported

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The scalar test in the compact kernel is the split average of the normalized
constant term, with the correction for the modulus of the base point. -/
def LeviAverageStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) [TopologicalSpace X]
    (Y : Type z) [TopologicalSpace Y] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R), R.IsInnerType →
    ∃ e : (P.leviSlice × R.splitComponent) ≃ₜ* P.leviSubgroup,
      (∀ l a, (e (l, a) : G) = ((l : R.zeroGroup) : G) * a) ∧
      ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
        [MeasurableSpace R.splitComponent] [BorelSpace R.splitComponent]
        [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
        [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
        (μL : Measure P.leviSlice) (μZ : Measure R.splitComponent) (μN : Measure P.nilradicalSubgroup)
        (μA : Measure P.splitPartSlice) [μL.IsHaarMeasure] [μZ.IsHaarMeasure] [μN.IsHaarMeasure]
        [μA.IsHaarMeasure] (μ : Measure R.zeroGroup) (dg : Measure G) [dg.IsHaarMeasure]
        (c : ℝ≥0) (r : ℝ), 0 < c → 0 < r →
        μ = c • Measure.map P.inducingSliceCompactMul ((μL.prod μN).prod R.maximalCompactHaar) →
        dg = ENNReal.ofReal r • splitProductMeasure μ μZ →
        ∀ (B : TwistedSpace G X) (C : TwistedSpace P.leviSubgroup Y) (L : LeviChart B C),
          (∀ z, L.i z = (z : G)) →
          ∀ (n : P.nilradicalSubgroup ≃ₜ* L.U) (k : R.maximalCompact ≃ₜ* L.K),
          (∀ x, (n x : G) = x) → (∀ x, (k x : G) = x) →
          letI := R.locallyCompactSpace
          ∀ (y : Y) (θ : R.maximalCompact ≃ₜ* R.maximalCompact),
          (∀ x, (θ x : G) = B.ad (L.j y) x) →
          ∀ (ψ : G →* ℂˣ), Continuous ψ → ∀ (ν : P.ComplexDual) (χ : R.splitComponent →* ℂˣ),
          Continuous χ → (∀ H : R.lieSplitComponent,
            Complex.exp (ν (P.centralSplitInclusion H)) =
              (χ ⟨R.exp H.val, R.exp_mem_splitComponent H.property⟩ : ℂ)⁻¹) →
          ∀ (φ : X → ℂ) (f : GlobalTestFunction R) (F : C_c(R.zeroGroup, ℂ)),
          (∀ g, f.val g = φ (B.left g (L.j y))) →
          (∀ h, F h = (r : ℂ) * splitAverage χ μZ f (h : G)) →
          ∀ m : P.zeroLeviSubgroup,
          let dm := (μL.prod μZ).map e
          let dk := R.maximalCompactHaar
          (∫ p, ((ψ p.1 : ℂ) * ((c : ℝ) : ℂ)) *
            P.inducedLeviTestCoefficient ν F p.1⁻¹ (θ p.1⁻¹) m p.2 ∂dk.prod (μA.prod μN)) /
              (NNReal.sqrt (L.modulus y) : ℂ) =
            ∫ q, let z := e (P.leviSliceCoordinates (m, q.1), q.2)
              Complex.exp (ν (P.splitCoord z)) * L.constantTerm dg dm ψ φ (C.left z y)
              ∂μA.prod μZ

end Langlands.Stabilization.Local.WeightedReal
