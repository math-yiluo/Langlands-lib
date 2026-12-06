import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence

/-!
# Irreducible admissible blocks as distributional quotients of principal series

For `F = ℝ` or `ℂ`, this module states that the `K`-finite functions of every irreducible
admissible block of `GL_n(F)` are the image of the `K`-finite functions of a smooth principal
series under `f ↦ (g ↦ Λ((R(g) f)|K))`. Here `Λ` is a finite-order distribution on
`K = O(n)` or `U(n)`, expressed by finite measures applied to iterated right derivatives
in the Lie algebra of `K`. The module also states the reduction of the existence of
meromorphic presentations of the archimedean unnormalized intertwining operators to this
property. See the paired Markdown.
-/

noncomputable section

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

variable (F : Type) [RCLike F]

/-- The operator `f ↦ (g ↦ ∑_j c_j ∫_K (R(D_j) R(g) f)(k) dν_j(k))` on functions on
`GL_n(F)`, using the supplied measurable space on `K`. The derivative `R(D_j)` is the
iterated right derivative along the word `D_j` of real matrix directions. -/
def distributionTransform {n : ℕ} [MeasurableSpace (unitaryCompact F n)] {r : ℕ}
    (D : Fin r → List (Matrix (Fin n) (Fin n) F)) (c : Fin r → ℂ)
    (ν : Fin r → Measure (unitaryCompact F n)) (f : Langlands.GeneralLinear n F → ℂ) :
    Langlands.GeneralLinear n F → ℂ :=
  fun g => ∑ j, c j * ∫ k, iteratedRightDerivative F (D j)
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g f)
      (k : Langlands.GeneralLinear n F) ∂(ν j)

/-- For each irreducible admissible block `π` of `GL_n(F)`, there are continuous characters
`χ_0, χ_1, …` of `Fˣ`, finitely many words `D_j` in the Lie algebra of `K` (skew-Hermitian
matrices), complex coefficients `c_j` and finite Borel measures `ν_j` on `K` for which
`distributionTransform` maps the `K`-finite functions of `principalSeries F n χ` onto
the `K`-finite functions of `π`. -/
def PrincipalSeriesDistributionQuotientFor : Prop :=
  ∀ (n : ℕ) (π : Block F n), π.IsIrreducibleAdmissible →
    letI : MeasurableSpace (unitaryCompact F n) := borel _
    ∃ χ : ℕ → Fˣ → ℂ,
      (∀ i, Continuous (χ i) ∧ χ i 1 = 1 ∧ ∀ a b, χ i (a * b) = χ i a * χ i b) ∧
      ∃ (r : ℕ) (D : Fin r → List (Matrix (Fin n) (Fin n) F)) (c : Fin r → ℂ)
        (ν : Fin r → Measure (unitaryCompact F n)),
        (∀ j, IsFiniteMeasure (ν j)) ∧
        (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
        (∀ f ∈ kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
          distributionTransform F D c ν f ∈ π.KFinite) ∧
        ∀ f ∈ π.KFinite,
          ∃ f' ∈ kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
            distributionTransform F D c ν f' = f

/-- The distributional-quotient property of irreducible admissible blocks for `GL_n(ℝ)` and
for `GL_n(ℂ)`. -/
def PrincipalSeriesDistributionQuotient : Prop :=
  PrincipalSeriesDistributionQuotientFor ℝ ∧ PrincipalSeriesDistributionQuotientFor ℂ

/-- For `F` with `RCLike F` and a Borel measurable space, the distributional-quotient
property for irreducible admissible blocks of `GL_n(F)` implies the existence of
meromorphic presentations of the unnormalized intertwining operators `M(σ, π, ·)`. -/
def UnnormalizedPresentationReduction : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] [BorelSpace F],
    PrincipalSeriesDistributionQuotientFor F → UnnormalizedPresentationExistenceFor F

end Langlands.NormalizedIntertwining.Archimedean
