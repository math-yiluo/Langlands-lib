import Mathlib.Analysis.Fourier.Inversion

/-! # Fourier coefficients and cutoffs in real height coordinates -/

noncomputable section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

/-- Height coefficient at `X`. The spectral parameter is `2πi` times the
covector represented by `t`. -/
def heightCoefficient (J : A → ℂ) (X : A) : ℂ :=
  ∫ t, (𝐞 (-⟪t, X⟫) : ℂ) * J t

/-- The positive transform of the height test in MW V.1.2. -/
def heightHat (b : A → ℂ) (t : A) : ℂ :=
  ∫ X, (𝐞 ⟪X, t⟫ : ℂ) * b X

/-- The bilinear pairing on p. 470 of MW. -/
def heightPairing (J b : A → ℂ) : ℂ := ∫ X, heightCoefficient J X * b X

/-- The frequency integral for multiplication by a cutoff on a projected height.
`i` is the map on frequencies dual to the projection. -/
def spectralCutoff {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    (i : B →L[ℝ] A) (J : A → ℂ) (b : B → ℂ) (u : A) : ℂ :=
  ∫ t, J (u + i t) * heightHat b (-t)

/-- The two pairings in MW V.1.2 and Waldspurger §6.4, and the effect of
an imaginary twist on the height coefficient. -/
def HeightFourierStatement
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] : Prop :=
  ∀ (J b : A → ℂ), Integrable J → Integrable b →
    (∀ X, Integrable (fun t => (𝐞 (-⟪t, X⟫) : ℂ) * J t)) ∧
    Continuous (heightCoefficient J) ∧
    (∀ u X, heightCoefficient (fun t => J (t + u)) X =
      (𝐞 ⟪u, X⟫ : ℂ) * heightCoefficient J X) ∧
    Integrable (fun X => heightCoefficient J X * b X) ∧
    Integrable (fun t => J t * heightHat b (-t)) ∧
    heightPairing J b = (∫ t, J t * heightHat b (-t)) ∧
    (∀ t, heightHat (fun X => conj (b X)) (-t) = conj (heightHat b t)) ∧
    Integrable (fun X => heightCoefficient J X * conj (b X)) ∧
    Integrable (fun t => J t * conj (heightHat b t)) ∧
    heightPairing J (fun X => conj (b X)) = (∫ t, J t * conj (heightHat b t))

/-- Fourier inversion for a cutoff in a quotient height. This includes the
full-height case of MW V.1.2 (4) and the transform used after descent on p. 471. -/
def ProjectedFourierStatement
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    (p : A →L[ℝ] B) (i : B →L[ℝ] A) : Prop :=
  (∀ X t, ⟪i t, X⟫ = ⟪t, p X⟫) →
  ∀ (J : A → ℂ) (b : B → ℂ), Continuous J → Integrable J →
    Continuous b → Integrable b → Integrable (fun t => heightHat b (-t)) →
    Integrable (spectralCutoff i J b) ∧
    (∀ X, heightCoefficient (spectralCutoff i J b) X = heightCoefficient J X * b (p X)) ∧
    (Integrable (heightCoefficient J) →
      Integrable (fun X => heightCoefficient J X * b (p X)) ∧
      ∀ u, spectralCutoff i J b u = heightHat (fun X => heightCoefficient J X * b (p X)) u)

/-- Fourier pairing and projected inversion for a pair of real height spaces. -/
def HeightInversionStatement
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] : Prop :=
  HeightFourierStatement A ∧ ∀ p i, ProjectedFourierStatement A B p i

end Langlands.Stabilization.Local.WeightedReal
