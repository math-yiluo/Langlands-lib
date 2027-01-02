import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeIntertwiningStatement
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.InductionContinuousVectors

/-! # Holomorphic opposite intertwining on compact multiplicity spaces -/

noncomputable section

open MeasureTheory Langlands.RealReductive
open Langlands.Archimedean (intertwiners kFiniteVectors linearRepresentation)
open scoped InnerProductSpace Matrix

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The unnormalized opposite integral on the fixed compact multiplicity space
is a holomorphic family of endomorphisms in the open chamber. Its restriction
to that chamber is uniquely determined by the indicated scalar integrals. -/
def OppositeBlockStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G), R.IsInnerType →
    ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup),
      IsIrreducibleTemperedInducingRepresentation P σ →
      let N := P.coverNbar (MonoidHom.id G)
      letI : MeasurableSpace N := borel N
      ∀ μ : Measure N, μ.IsHaarMeasure →
      ∀ (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
      let D := P.positiveConeTranslate 0
      let H := intertwiners σ.action P.zeroLevi.maximalCompact d
        (τ.comp P.zeroLeviCompactInclusion)
      let W := kFiniteVectors (linearRepresentation σ.action) P.zeroLevi.maximalCompact
      let f := fun (T : H) (x : Fin d → ℂ) (k : R.maximalCompact) => T.val (τ k⁻¹ *ᵥ x)
      let realizes := fun (ν : P.ComplexDual) (U : Module.End ℂ H) =>
        ∀ T x (k : R.maximalCompact), ∀ z ∈ W,
          let b := fun n : N => ⟪z, P.compactExtension σ ν (f T x) ((k : G) * (n : G))⟫_ℂ
          Integrable b μ ∧ ⟪z, f (U T) x k⟫_ℂ = ∫ n, b n ∂μ
      FiniteDimensional ℂ H ∧
      ∃ J : P.ComplexDual → Module.End ℂ H,
        (∀ ν ∈ D, realizes ν (J ν) ∧ ∀ U, realizes ν U → U = J ν) ∧
        ∀ ℓ : Module.Dual ℂ (Module.End ℂ H), AnalyticOnNhd ℂ (fun ν => ℓ (J ν)) D

end Langlands.Stabilization.Local.WeightedReal
