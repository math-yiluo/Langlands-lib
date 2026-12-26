import Langlands.Stabilization.Local.WeightedReal.HeightFourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Order.Interval.Finset.Defs

/-! # The rational theta formula for a generating character (MW IX.5.7 (1)–(5))

All spectra use the fixed axis `E` of the inducing Levi. For a larger Levi the transverse
space `K` and its orthogonal complement give respectively the relative and central variables.
-/

noncomputable section

open MeasureTheory Langlands.Stabilization.Local.WeightedReal Classical
open scoped RealInnerProductSpace FourierTransform

namespace Langlands.Stabilization.Local.Archimedean

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The inner Fourier integral over central twists at fixed relative twist `μ`, the
quantity `B(μ)` in IX.5.7. Only the projection of `X` to `Kᗮ` enters the phase. -/
def centralHeightSlice (K : Submodule ℝ E) (F : E → ℂ) (X : E) (μ : K) : ℂ :=
  ∫ l : ↥Kᗮ, (𝐞 (-⟪(l : E), X⟫) : ℂ) * F ((μ : E) + l)

/-- The height identity for a generating distribution, from theta recursion, localization
at each projected height, the rational constant term equations for induced characters and
the weighted character expansion. `I` evaluates constant terms, `J` the ordinary weighted
character and `P` the rational weighted characters of induced distributions. -/
def RhoGeneratorStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type v} [PartialOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] (K : ι → Submodule ℝ E) (ρ : ι → E → ℂ),
    (∀ a (μ : K a) (l : ↥(K a)ᗮ), ρ a ((μ : E) + l) = ρ a μ) →
    ∀ (T : ι → Type w) (C : ∀ a, Set (T a)) (cut : ∀ a, E → T a → T a)
      (Φ : ∀ a b, T a → T b) (I J Θ : ∀ a, T a → E → ℂ) (P : ∀ a, ι → T a → E → ℂ),
      (∀ a X f, cut a X f ∈ C a) →
      (∀ a X f, Θ a (cut a X f) X = Θ a f X) →
      (∀ a b, b < a → ∀ f ∈ C a, ∀ X μ,
        centralHeightSlice (K b) (I b (cut b X (Φ a b f))) X μ =
        centralHeightSlice (K b) (P a b f) X μ) →
      (∀ a, ∀ f ∈ C a, Integrable (fun t => ρ a t * I a f t)) →
      (∀ a b, b < a → ∀ f ∈ C a, Integrable (fun t => ρ b t * P a b f t)) →
      (∀ a, ∀ f ∈ C a, ∀ t, J a f t = ρ a t * I a f t +
        ∑ b ∈ Finset.Iio a, ρ b t * P a b f t) →
      (∀ a, ∀ f ∈ C a, ∀ X, Θ a f X = heightCoefficient (J a f) X -
        ∑ b ∈ Finset.Iio a, Θ b (Φ a b f) X) →
      ∀ a, ∀ f ∈ C a, ∀ X, Θ a f X = heightCoefficient (fun t => ρ a t * I a f t) X

end Langlands.Stabilization.Local.Archimedean
