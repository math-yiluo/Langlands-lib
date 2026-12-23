import Langlands.Global.RankinSelberg.EqualAnalyticPoissonGL

/-! # Adelic Fourier identity for the half quadratic form -/

noncomputable section
open NumberField MeasureTheory
open scoped Matrix

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic

universe u

variable {k : Type u} [Field k] [NumberField k] {n : ℕ}

local instance rowMeasurable (k : Type u) [Field k] [NumberField k] (n : ℕ) :
    MeasurableSpace (RowVector k n) := borel _

/-- The rational half form in adelic row coordinates. -/
def halfPhase (B : RationalGL k n) (ψ : AddChar (Adeles k) ℂ) (x : RowVector k n) : ℂ :=
  ψ (algebraMap k (Adeles k) (2 : k)⁻¹ *
    ∑ j, x 0 j * (x * (AdelicGL.rational k n B).val) 0 j)

/-- Positive Fourier transform with the rational Gram matrix, in the same
coordinates as the adelic Lie transform. -/
def gramFourier (B : RationalGL k n) (ψ : AddChar (Adeles k) ℂ)
    (f : RowVector k n → ℂ) (x : RowVector k n) : ℂ :=
  fourierTransform k n ψ f (x * (AdelicGL.rational k n B).val)

/-- The global Fourier identity with constant one and absolute convergence
of both phase integrals, before factorization into local integrals. -/
def AdelicPhaseStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k] [CompactSpace (AdeleQuotient k)]
    {n : ℕ} (B : RationalGL k n), B.valᵀ = B.val →
    ∀ (ψ : AddChar (Adeles k) ℂ), IsStandardAdditiveCharacter k ψ →
    ∀ f ∈ schwartzBruhat k n,
      Integrable (fun x => gramFourier B ψ f x * halfPhase B ψ x) (rectangleMeasure k 1 n) ∧
      Integrable (fun x => f x * (halfPhase B ψ x)⁻¹) (rectangleMeasure k 1 n) ∧
      (∫ x, gramFourier B ψ f x * halfPhase B ψ x ∂rectangleMeasure k 1 n) =
        ∫ x, f x * (halfPhase B ψ x)⁻¹ ∂rectangleMeasure k 1 n

end Langlands.Endoscopy.LieGlobal
