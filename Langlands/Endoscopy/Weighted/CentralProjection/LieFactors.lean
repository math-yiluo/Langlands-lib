import Langlands.Endoscopy.Weighted.HyperspecialUnit
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Discriminants and integrability for the weighted Lie comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open ActionOrbital MulAction QuotientIntegration MeasureTheory

universe u v w i j

/-- Every tangent vector is the sum of a central vector and a vector from the cover. -/
def SpansModuloCenter {F A B : Type*} [Field F] [LieRing A] [LieAlgebra F A]
    [LieRing B] [LieAlgebra F B] (d : B →ₗ⁅F⁆ A) : Prop :=
  ∀ a, ∃ b, ∀ t : A, ⁅a - d b, t⁆ = 0

/-- Two local facts for `weightedLieIntegral`. Central translation and a Lie
inclusion with central complement preserve the discriminant. On a closed
orbit the compact open unit test times a locally constant weight is integrable. -/
def LieFactorsStatement : Prop :=
  (∀ (F : Type u) [Field F] {A : Type v} {B : Type w}
    [LieRing A] [LieAlgebra F A] [LieRing B] [LieAlgebra F B]
    (d : B →ₗ⁅F⁆ A), Function.Injective d → SpansModuloCenter d →
    ∀ (z : A), (∀ a : A, ⁅z, a⁆ = 0) →
    ∀ (e : A ≃ₗ⁅F⁆ A) (x : A) (y : B), e x = z + d y →
      lieDiscriminant F x = lieDiscriminant F y) ∧
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
    {A : Type v} [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A]
    [MulAction G A] [ContinuousSMul G A] (x : A), IsClosed (orbit G x) →
    ∀ [MeasurableSpace (LeftQuotient (stabilizer G x))]
      [BorelSpace (LeftQuotient (stabilizer G x))]
      (ν : Measure (LeftQuotient (stabilizer G x))) [IsLocallyFiniteMeasure ν]
      {P : Type i} [Finite P] {V : Type j} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      (μ : Measure V) [μ.IsAddHaarMeasure] (Y : LeftQuotient (stabilizer G x) → P → V)
      (K : OpenSubgroup G), (∀ g, ∀ k ∈ K, Y (Quotient.mk _ (g * k)) = Y (Quotient.mk _ g)) →
    ∀ (U : Set A), IsOpen U → IsCompact U →
      Integrable (arthurIntegrand μ Y (orbitFunction G x (unitTest U))) ν

end Langlands.Endoscopy.Weighted.CentralProjection
