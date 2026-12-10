import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement

/-!
# The five parts of `DiscreteSeriesCartanCharacterStatement`

`DiscreteSeriesCartanCharacterStatement R` (Harish-Chandra 1966, §41, Theorem 16, printed p. 96;
Knapp 1986, Theorem 12.7, printed p. 436, and §XII.7, Theorem 12.26 and its proof, printed
pp. 460–467) is the conjunction of five assertions under common hypotheses: `R` has connected
real points, `𝔥` is a θ-stable Cartan subalgebra of split rank `0` with Cartan subgroup `B`, `P`
is a positive system and `μ` is a Haar measure on `⁰G`. This module states each assertion
separately, with these hypotheses and with the text of the conjunct:

* `DiscreteSeriesCartanExpansionStatement`: (a), the alternating Weyl expansion;
* `DiscreteSeriesCartanParameterNumeratorStatement`: (a′), the discrete series of a regular
  parameter, for connected `⁰G`;
* `LimitOfDiscreteSeriesCartanNumeratorStatement`: (a″), the nondegenerate limits of discrete
  series, for connected `⁰G`;
* `DiscreteSeriesCartanVanishingStatement`: the first half of (b), the characters that never
  occur;
* `DiscreteSeriesCartanOccurrenceStatement`: the second half of (b), the characters that occur;

and two implications:

* `DiscreteSeriesCartanCharacterReductionStatement`: the five parts imply
  `DiscreteSeriesCartanCharacterStatement`;
* `DiscreteSeriesCartanVanishingReductionStatement`: (a) implies the first half of (b).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Part (a) of `DiscreteSeriesCartanCharacterStatement`: the alternating Weyl expansion**
(Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986, Theorem 12.7, printed p. 436,
and §XII.7, Theorem 12.26 and its proof, printed pp. 460–467; for the passage to finitely many
components compare Knapp 1986, §XII.8, Proposition 12.32 and (12.78), printed pp. 470–471).
Under the hypotheses of `DiscreteSeriesCartanCharacterStatement` (`R` with connected real points,
`𝔥` θ-stable of split rank `0`, `P` a positive system, `μ` a Haar measure on `⁰G`): for every
discrete series or nondegenerate limit of discrete series `δ` modulo `A_G`, with `A_G` acting by
`χ⁻¹`, and every regular character function `Θ` of `δ`,
`Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on the regular points of the ρ-cover for some genuine
character `η` and some `c ∈ ℂ`. -/
def DiscreteSeriesCartanExpansionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
  ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure →
    (∀ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ),
      (R.IsDiscreteSeriesModuloSplit μ χ δ ∨ R.IsNondegenerateLimitModuloSplit hR χ δ) →
      IsRegularCharacterFunction (R := R) δ χ μ Θ →
      ∃ (η : R.rhoCover 𝔥 P →* ℂˣ) (c : ℂ),
        R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η c)

/-- **Part (a′) of `DiscreteSeriesCartanCharacterStatement`: the discrete series of a regular
parameter** (Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986, Theorem 12.7,
printed p. 436). Under the hypotheses of `DiscreteSeriesCartanCharacterStatement`, with `⁰G`
connected: if `A_G` acts on `δ` by `χ⁻¹` for a continuous `χ`, `Θ` is a regular character
function of `δ`, the restriction of `δ` to `⁰G` is the discrete series of regular parameter `λ₀`
on a compact Cartan subalgebra `𝔱 ⊆ 𝔥` of `⁰𝔤` (`IsDiscreteSeriesOfParameter`), and the positive
system of `λ₀` is the restriction to `𝔱` of a positive system `P₀` of `𝔥`, then
`Δ Θ = (−1)^q ε_I(P₀, P) Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` for a genuine `η` whose differential
restricts to `λ₀` on `𝔱` (`HasSignedCartanNumerator`). -/
def DiscreteSeriesCartanParameterNumeratorStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  let R₀ := R.zeroReductive hR
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
  ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure →
    (ConnectedSpace R.zeroGroup →
      ∀ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
        (Θ : R.zeroGroup → ℂ), Continuous χ →
      (∀ (a : R.splitComponent) (x : δ.Space), δ.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) →
      IsRegularCharacterFunction (R := R) δ χ μ Θ →
      ∀ (𝔱 : LieSubalgebra ℝ R₀.lieAlgebra) (lam₀ : 𝔱 →ₗ[ℝ] ℂ) (μ₀ : Measure R₀.zeroGroup),
        R₀.IsDiscreteSeriesOfParameter 𝔱 lam₀ μ₀ (δ.restrict R.zeroGroup) →
        (∀ X : 𝔱, ∃ Y : 𝔥, ((X : R₀.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸)) →
        ∀ P₀ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P₀ →
        (∀ α' : 𝔱 →ₗ[ℝ] ℂ, α' ∈ R₀.positiveRootsOfForm 𝔱 lam₀ ↔ ∃ α ∈ P₀, ∀ (X : 𝔱) (Y : 𝔥),
          ((X : R₀.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) → α' X = α Y) →
        ∃ lam : 𝔥 →ₗ[ℝ] ℂ,
          (∀ (X : 𝔱) (Y : 𝔥), ((X : R₀.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) →
            lam₀ X = lam Y) ∧
          R.HasSignedCartanNumerator 𝔥 P₀ P Θ lam)

/-- **Part (a″) of `DiscreteSeriesCartanCharacterStatement`: nondegenerate limits of discrete
series** (Knapp 1986, §XII.7, Theorem 12.26 and its proof, printed pp. 460–467). Under the
hypotheses of `DiscreteSeriesCartanCharacterStatement`, with `⁰G` connected: if `δ` is a discrete
series or a nondegenerate limit of discrete series modulo `A_G`, `Θ` is a regular character
function of `δ`, the restriction of `δ` to the identity component of `⁰G` is the limit of
discrete series `π(λ₀, Δ⁺)` of data `(𝔱, λ₀, Δ⁺)` with `𝔱 ⊆ 𝔥` (`IsLimitOfDiscreteSeries`), and
`Δ⁺` is the restriction to `𝔱` of a positive system `P₀` of `𝔥`, then
`Δ Θ = (−1)^q ε_I(P₀, P) Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` for a genuine `η` whose differential
restricts to `λ₀` on `𝔱` (`HasSignedCartanNumerator`). -/
def LimitOfDiscreteSeriesCartanNumeratorStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  let R₀ := R.zeroReductive hR
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
  ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure →
    (ConnectedSpace R.zeroGroup →
      ∀ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
        (Θ : R.zeroGroup → ℂ),
      (R.IsDiscreteSeriesModuloSplit μ χ δ ∨ R.IsNondegenerateLimitModuloSplit hR χ δ) →
      IsRegularCharacterFunction (R := R) δ χ μ Θ →
      ∀ (𝔱 : LieSubalgebra ℝ R₀.identityComponent.lieAlgebra) (lam₀ : 𝔱 →ₗ[ℝ] ℂ)
        (Δ : Set (𝔱 →ₗ[ℝ] ℂ)),
        R₀.identityComponent.IsLimitOfDiscreteSeries 𝔱 lam₀ Δ
          ((δ.restrict R.zeroGroup).restrict (Subgroup.connectedComponentOfOne R.zeroGroup)) →
        (∀ X : 𝔱, ∃ Y : 𝔥,
          ((X : R₀.identityComponent.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸)) →
        ∀ P₀ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P₀ →
        (∀ α' : 𝔱 →ₗ[ℝ] ℂ, α' ∈ Δ ↔ ∃ α ∈ P₀, ∀ (X : 𝔱) (Y : 𝔥),
          ((X : R₀.identityComponent.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) →
            α' X = α Y) →
        ∃ lam : 𝔥 →ₗ[ℝ] ℂ,
          (∀ (X : 𝔱) (Y : 𝔥),
            ((X : R₀.identityComponent.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) →
              lam₀ X = lam Y) ∧
          R.HasSignedCartanNumerator 𝔥 P₀ P Θ lam)

/-- **The first half of part (b) of `DiscreteSeriesCartanCharacterStatement`: the characters
fixed by an element of imaginary signature `−1` never occur** (Harish-Chandra 1966, §41,
Theorem 16, printed p. 96; Knapp 1986, Theorem 12.26 (b), printed p. 460). Under the hypotheses
of `DiscreteSeriesCartanCharacterStatement`: if a genuine character `η` of the ρ-cover equals its
translate by an element `n` of the normalizer of `B` with `ε_I(P, n · P) = −1`, then the
coefficient of `η` in `Δ Θ` (`IsRhoCoverCoefficient`) is `0` for every discrete series or
nondegenerate limit of discrete series `δ` modulo `A_G` and every regular character function `Θ`
of `δ`. -/
def DiscreteSeriesCartanVanishingStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
  ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure →
    (∀ η : R.rhoCover 𝔥 P →* ℂˣ, R.IsGenuineRhoCoverCharacter 𝔥 P η →
      (∃ (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
          (P' : Finset (𝔥 →ₗ[ℝ] ℂ)), R.IsConjugatePositiveSystem 𝔥 (n : R.zeroGroup) P P' ∧
        R.imaginarySignature 𝔥 P P' = -1 ∧
        ∀ x, ((η x : ℂˣ) : ℂ) =
          R.rhoCoverWeylTranslate 𝔥 (n : R.zeroGroup) P P' (fun y => ((η y : ℂˣ) : ℂ)) x) →
      ∀ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
        (Θ : R.zeroGroup → ℂ),
        (R.IsDiscreteSeriesModuloSplit μ χ δ ∨ R.IsNondegenerateLimitModuloSplit hR χ δ) →
        IsRegularCharacterFunction (R := R) δ χ μ Θ →
        R.IsRhoCoverCoefficient 𝔥 P Θ η 0)

/-- **The second half of part (b) of `DiscreteSeriesCartanCharacterStatement`: every other
genuine character occurs** (Harish-Chandra 1966, §41, Theorem 16, printed p. 96, with the
existence of the discrete series; Knapp 1986, §XII.7, Theorem 12.26, printed pp. 460–467). Under
the hypotheses of `DiscreteSeriesCartanCharacterStatement`: if a genuine character `η` of the
ρ-cover equals none of its translates by elements of the normalizer of `B` of imaginary signature
`−1`, then `η` has a nonzero coefficient in `Δ Θ` for some discrete series or nondegenerate limit
of discrete series `δ` modulo `A_G` and some regular character function `Θ` of `δ`, where `δ` is
a discrete series modulo `A_G` if the differential of `η` is regular and a nondegenerate limit
modulo `A_G` if it is singular. -/
def DiscreteSeriesCartanOccurrenceStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
  ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure →
    (∀ η : R.rhoCover 𝔥 P →* ℂˣ, R.IsGenuineRhoCoverCharacter 𝔥 P η →
      (¬ ∃ (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
          (P' : Finset (𝔥 →ₗ[ℝ] ℂ)), R.IsConjugatePositiveSystem 𝔥 (n : R.zeroGroup) P P' ∧
        R.imaginarySignature 𝔥 P P' = -1 ∧
        ∀ x, ((η x : ℂˣ) : ℂ) =
          R.rhoCoverWeylTranslate 𝔥 (n : R.zeroGroup) P P' (fun y => ((η y : ℂˣ) : ℂ)) x) →
      ∃ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
        (Θ : R.zeroGroup → ℂ),
        (R.IsDiscreteSeriesModuloSplit μ χ δ ∨ R.IsNondegenerateLimitModuloSplit hR χ δ) ∧
        IsRegularCharacterFunction (R := R) δ χ μ Θ ∧
        (∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient 𝔥 P Θ η c) ∧
        ((∃ lam : 𝔥 →ₗ[ℝ] ℂ, R.IsRhoCoverDifferential 𝔥 P η lam ∧
            R.IsRegularParameter 𝔥 lam) → R.IsDiscreteSeriesModuloSplit μ χ δ) ∧
        ((∃ lam : 𝔥 →ₗ[ℝ] ℂ, R.IsRhoCoverDifferential 𝔥 P η lam ∧
            ¬ R.IsRegularParameter 𝔥 lam) → R.IsNondegenerateLimitModuloSplit hR χ δ))

/-- **The five parts imply `DiscreteSeriesCartanCharacterStatement`**: parts (a), (a′), (a″)
and the two halves of (b), at the same universes, imply the statement, which is their
conjunction under the common hypotheses. -/
def DiscreteSeriesCartanCharacterReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  DiscreteSeriesCartanExpansionStatement.{u, v, w} R →
  DiscreteSeriesCartanParameterNumeratorStatement.{u, v, w} R →
  LimitOfDiscreteSeriesCartanNumeratorStatement.{u, v, w} R →
  DiscreteSeriesCartanVanishingStatement.{u, v, w} R →
  DiscreteSeriesCartanOccurrenceStatement.{u, v, w} R →
    DiscreteSeriesCartanCharacterStatement.{u, v, w} R

/-- **Part (a) implies the first half of part (b)** (the deduction in the design note, item
S14.5 (b)): if `Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η₁)` for every admissible `δ` and every
regular character function `Θ` of `δ`, then the coefficient of a genuine character `η` fixed by
an element of imaginary signature `−1` is `c` times the sum of the `ε_I(w)` over the `w` with
`w · η₁ = η`, which is `0`. -/
def DiscreteSeriesCartanVanishingReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  DiscreteSeriesCartanExpansionStatement.{u, v, w} R →
    DiscreteSeriesCartanVanishingStatement.{u, v, w} R

end Langlands.RealReductive
