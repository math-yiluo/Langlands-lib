import Langlands.Stabilization.Local.WeightedReal.LeviHaar
import Langlands.Stabilization.Local.WeightedReal.LeviModulus

/-! # Integrated action of the normalized constant term on the full Levi -/

noncomputable section

open MeasureTheory Langlands.RealReductive Langlands.Endoscopy
open Langlands.TraceFormula.Local.ConstantTerm
open scoped NNReal CompactlySupported

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z t

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The compact kernel gives the integrated full Levi action of the
normalized constant term, with absolute convergence on every vector. -/
def LeviActionStatement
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
        [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
        [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
        (μM : Measure P.zeroLevi.zeroGroup) (μZ : Measure R.splitComponent)
        (μN : Measure P.nilradicalSubgroup) (μA : Measure P.splitPartSlice)
        [μM.IsHaarMeasure] [μZ.IsHaarMeasure] [μN.IsHaarMeasure] [μA.IsHaarMeasure]
        (μ : Measure R.zeroGroup) (dg : Measure G) [dg.IsHaarMeasure]
        (c : ℝ≥0) (r : ℝ), 0 < c → 0 < r →
        let μL := P.leviSliceProductMeasure μM μA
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
          let dm := (μL.prod μZ).map e
          let dk := R.maximalCompactHaar
          let g := fun m => ∫ p, ((ψ p.1 : ℂ) * ((c : ℝ) : ℂ)) *
            P.inducedLeviTestCoefficient ν F p.1⁻¹ (θ p.1⁻¹) m p.2 ∂dk.prod (μA.prod μN)
          dm.IsHaarMeasure ∧
          ∀ (τ : HilbertRepresentation.{v,t} P.zeroLeviSubgroup) (x : τ.Space),
            let U := fun m => (g (P.zeroLeviZeroGroupEquiv m) / (NNReal.sqrt (L.modulus y) : ℂ)) •
              τ.action m x
            let V := fun z => (Complex.exp (ν (P.splitCoord z)) *
              L.constantTerm dg dm ψ φ (C.left z y)) • τ.action (P.zeroLeviPart z) x
            Integrable U μM ∧ Integrable V dm ∧ (∫ m, U m ∂μM) = ∫ z, V z ∂dm

end Langlands.Stabilization.Local.WeightedReal
