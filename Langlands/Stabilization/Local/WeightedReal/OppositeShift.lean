import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningStatement
import Langlands.Representation.RealReductive.InductionMultiplication
import Langlands.Representation.RealReductive.NilradicalCoefficientSpace

/-! # A determinant multiplier and the opposite intertwining integral -/

noncomputable section

open MeasureTheory Filter Langlands.RealReductive
open Langlands.Archimedean (kFiniteVectors linearRepresentation)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A normalized translate of the nilradical coefficient shifts the integral
at a single evaluation point. This gives a holomorphic integral on a translated
chamber for the multiplied sections. -/
def OppositeShiftStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) (P : ParabolicPair R),
    let N := P.coverNbar (MonoidHom.id G)
    let δ := fun j : ℕ => ParabolicPair.ComplexDual.ofReal (P := P) (((4 * j : ℕ) : ℝ) • P.rho)
    let D := fun j => {ν : P.ComplexDual | ν + δ j ∈ P.positiveConeTranslate 0}
    let w := fun (j : ℕ) (g x : G) => (P.nilradicalCoeffDet (g⁻¹ * x) /
      P.nilradicalCoeffDet 1) ^ (2 * j)
    (∀ n : N, P.nilradicalCoeffDet n = P.nilradicalCoeffDet 1) ∧
    ((P.IsMinimal ∨ (∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → 0 < P.rho H)) →
      ∀ ν, ∀ᶠ j in atTop, ν ∈ D j) ∧
    ∀ (j : ℕ) (g : G), ∃ c : C(R.maximalCompact, ℂ),
      (∀ k : R.maximalCompact, c k = w j g k) ∧ P.IsCompactInvariant c ∧
      ∀ (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
        (f : C(R.maximalCompact, σ.Space)) (hf : P.IsCompactCovariant σ f),
        let finite := fun (b : C(R.maximalCompact, σ.Space)) (hb : P.IsCompactCovariant σ b) =>
          P.compactPictureVector 0 hb ∈ kFiniteVectors (linearRepresentation
            (P.normalizedInductionRep σ 0)) R.maximalCompact
        finite f hf → ∃ hc : P.IsCompactCovariant σ ⇑(c • f), finite (c • f) hc ∧
          (∀ (ν : P.ComplexDual) (n : N),
            P.compactExtension σ ν ⇑(c • f) (g * (n : G)) =
              P.compactExtension σ (ν + δ j) f (g * (n : G))) ∧
          (R.IsInnerType → IsIrreducibleTemperedInducingRepresentation P σ →
            letI : MeasurableSpace N := borel N
            ∀ μ : Measure N, μ.IsHaarMeasure →
            ∀ z ∈ kFiniteVectors (linearRepresentation σ.action) P.zeroLevi.maximalCompact,
            let b := fun (ν : P.ComplexDual) (n : N) =>
              ⟪z, P.compactExtension σ ν ⇑(c • f) (g * (n : G))⟫_ℂ
            (∀ ν ∈ D j, Integrable (b ν) μ) ∧
            AnalyticOnNhd ℂ (fun ν => ∫ n, b ν n ∂μ) (D j))

end Langlands.Stabilization.Local.WeightedReal
