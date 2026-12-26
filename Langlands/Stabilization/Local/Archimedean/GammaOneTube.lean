import Langlands.Stabilization.Local.Archimedean.GammaOne

/-! # Bounds on tubes for sums of products of `Γ₁` (MW IX.5.4 (5))

We work on a complex parameter space `V` with a real part map `p` to `W`. The shifted arguments
`ℓ i z + c i` have real parts given by real linear forms on `p z`. Taking `ℓ` to be the evaluations
on restricted coroots and `c` imaginary gives the products in the description of `U` after (4).
The estimate permits cancellations between the products. -/

noncomputable section

open Complex

namespace Langlands.Stabilization.Local.Archimedean

universe v w u

section

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type u}

/-- The span of products over subsets of a finite list of shifted arguments. The list may
contain repeated forms with different shifts. -/
def gammaOneSpan (ℓ : ι → V →L[ℂ] ℂ) (c : ι → ℂ) (A : Finset ι) : Submodule ℂ (V → ℂ) :=
  Submodule.span ℂ {f | ∃ S ⊆ A, f = fun z => ∏ i ∈ S, gammaOneReg (ℓ i z + c i)}

/-- All arguments in the list avoid the poles of `Γ₁`. -/
def gammaOneRegular (ℓ : ι → V →L[ℂ] ℂ) (c : ι → ℂ) (A : Finset ι) (z : V) : Prop :=
  ∀ i ∈ A, ∀ k : ℤ, k ≠ 0 → ℓ i z + c i ≠ k

end

/-- Holomorphy on the imaginary axis and bounds for all Fréchet derivatives on compact ranges
of real parts in a tube where the sum has a holomorphic representative. -/
def GammaOneTubeStatement : Prop :=
  ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {ι : Type u} (p : V →L[ℝ] W) (ℓ : ι → V →L[ℂ] ℂ)
    (b : ι → W →L[ℝ] ℝ) (c : ι → ℂ) (A : Finset ι),
    (∀ i ∈ A, ℓ i ≠ 0) → (∀ i ∈ A, ∀ z, (ℓ i z + c i).re = b i (p z)) →
    ∀ f ∈ gammaOneSpan ℓ c A,
    AnalyticOnNhd ℂ f {z | p z = 0} ∧
    ∀ (U : Set W), IsOpen U → ∀ g : V → ℂ, AnalyticOnNhd ℂ g (p ⁻¹' U) →
      (∀ z, p z ∈ U → gammaOneRegular ℓ c A z → g z = f z) →
      ∀ K : Set W, IsCompact K → K ⊆ U → ∀ n : ℕ, ∃ C : ℝ,
        ∀ z : V, p z ∈ K → ‖iteratedFDeriv ℂ n g z‖ ≤ C

end Langlands.Stabilization.Local.Archimedean
