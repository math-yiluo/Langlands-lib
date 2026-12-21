import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # A relative density from two bilinear forms -/

noncomputable section
open scoped NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure

/-- A fixed form and a family of forms on `U` control the character of
an orbit density. At `x` the radicals are precisely the indicated images. -/
def RadicalDensityStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {P : Type} [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    (j : P →ₗ[F] U) (i : V →ₗ[F] U), Function.Injective j → Function.Injective i →
    ∀ (β : LinearMap.BilinForm F U) (B : V → LinearMap.BilinForm F U) (x : V),
    β.IsRefl → β.ker = LinearMap.range i → (∀ z, (B z).IsRefl) →
    (∀ z, LinearMap.range j ≤ (B z).ker) → (B x).ker = LinearMap.range j →
    (∀ a b, Continuous fun z => B z a b) →
    ∃ w : V → ℝ≥0, Continuous w ∧ 0 < w x ∧
      ∀ (A : U ≃ₗ[F] U) (S : P ≃ₗ[F] P) (T : V ≃ₗ[F] V),
      (∀ p, j (S p) = A (j p)) → (∀ v, i (T v) = A (i v)) →
      (∀ a b, β (A a) (A b) = β a b) →
      (∀ z a b, B (T z) (A a) (A b) = B z a b) →
      ∀ z, distribHaarChar F (LinearEquiv.det S) * w z =
        distribHaarChar F (LinearEquiv.det T) * w (T z)

end Langlands.Endoscopy.Tempered
