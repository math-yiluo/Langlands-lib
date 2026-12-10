import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Reduction of the alternating Weyl expansion to its connected and disconnected cases

`DiscreteSeriesCartanExpansionStatement R` (part (a) of `DiscreteSeriesCartanCharacterStatement`)
asserts `Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on an elliptic Cartan subgroup `B` for every
discrete series and every nondegenerate limit of discrete series modulo `A_G`. Parts (a′)
(`DiscreteSeriesCartanParameterNumeratorStatement`) and (a″)
(`LimitOfDiscreteSeriesCartanNumeratorStatement`) give this expansion, with its constant, when
`⁰G` is connected and the representation comes with a parameter on a compact Cartan subalgebra
`𝔱 ⊆ 𝔥` of `⁰𝔤` whose positive system is the restriction of a positive system of `𝔥`. This module
states what is missing to obtain (a) from (a′) and (a″):

* `DiscreteSeriesCartanDataStatement`: for connected `⁰G`, every discrete series modulo `A_G`
  restricts to `⁰G` as the discrete series of a regular parameter on a compact Cartan
  subalgebra `𝔱 ⊆ 𝔥` of `⁰𝔤` whose positive system is the restriction of a positive system of
  `𝔥` (Harish-Chandra's parametrization, Harish-Chandra 1966, §41, Theorem 16, printed p. 96;
  Knapp 1986, Theorem 9.20, printed p. 310, and Theorem 12.21, printed pp. 454–455);
* `LimitOfDiscreteSeriesCartanDataStatement`: the same for the nondegenerate limits of discrete
  series modulo `A_G`, with limit data `(𝔱, λ₀, Δ⁺)` (Knapp 1986, §XII.7, printed pp. 460–467);
* `DiscreteSeriesCartanExpansionDisconnectedStatement`: part (a) for the groups whose `⁰G` is
  disconnected (compare Knapp 1986, §XII.8, Proposition 12.32 and (12.78), printed
  pp. 470–471);

and two implications:

* `DiscreteSeriesCartanExpansionReductionStatement`: (a′), (a″) and the three statements above
  imply (a);
* `DiscreteSeriesCartanDataReductionStatement`: the parametrization of the discrete series
  (`DiscreteSeriesParametrizationStatement`) implies `DiscreteSeriesCartanDataStatement`.

`DiscreteSeriesCartanExpansionRankOneStatement` is the form of (a) for the groups of split rank
at most one (`RealReductiveGroup.HasSplitRankAtMostOne`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Part (a) of `DiscreteSeriesCartanCharacterStatement` in split rank at most one**: the
alternating Weyl expansion `DiscreteSeriesCartanExpansionStatement` for the groups all of whose
θ-stable Cartan subalgebras have split rank at most one (`HasSplitRankAtMostOne`). -/
def DiscreteSeriesCartanExpansionRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → DiscreteSeriesCartanExpansionStatement.{u, v, w} R

/-- **Discrete series meet the hypotheses of part (a′)** (Harish-Chandra's parametrization,
Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986, Theorem 9.20, printed p. 310,
and Theorem 12.21, printed pp. 454–455). Let `R` have connected real points, `𝔥` be a θ-stable
Cartan subalgebra of split rank `0`, `P` a positive system of its roots
(`IsCartanPositiveSystem`, as in part (a)), `μ` a Haar measure on `⁰G`, and `⁰G` be connected.
If `δ` is a discrete series modulo `A_G` with `A_G` acting by `χ⁻¹`
(`IsDiscreteSeriesModuloSplit`), then there are a Lie subalgebra `𝔱` of
`⁰𝔤` contained in `𝔥`, a linear form `λ₀` on `𝔱`, a measure `μ₀` on `⁰(⁰G)` and a positive
system `P₀` of the roots of `𝔥` such that the restriction of `δ` to `⁰G` is the discrete series
of parameter `λ₀` on `𝔱` (`IsDiscreteSeriesOfParameter`, which includes that `𝔱` is a compact
Cartan subalgebra of `⁰𝔤`, that `λ₀` is regular and that `μ₀` is a Haar measure), and the
positive system of `λ₀` consists of the restrictions to `𝔱` of the roots in `P₀`. -/
def DiscreteSeriesCartanDataStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  let R₀ := R.zeroReductive hR
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
  ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure →
    (ConnectedSpace R.zeroGroup →
      ∀ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ),
      R.IsDiscreteSeriesModuloSplit μ χ δ →
      ∃ (𝔱 : LieSubalgebra ℝ R₀.lieAlgebra) (lam₀ : 𝔱 →ₗ[ℝ] ℂ) (μ₀ : Measure R₀.zeroGroup),
        R₀.IsDiscreteSeriesOfParameter 𝔱 lam₀ μ₀ (δ.restrict R.zeroGroup) ∧
        (∀ X : 𝔱, ∃ Y : 𝔥, ((X : R₀.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸)) ∧
        ∃ P₀ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P₀ ∧
          ∀ α' : 𝔱 →ₗ[ℝ] ℂ, α' ∈ R₀.positiveRootsOfForm 𝔱 lam₀ ↔ ∃ α ∈ P₀, ∀ (X : 𝔱) (Y : 𝔥),
            ((X : R₀.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) → α' X = α Y)

/-- **Nondegenerate limits of discrete series meet the hypotheses of part (a″)** (Knapp 1986,
§XII.7, Theorem 12.26 and its proof, printed pp. 460–467). Let `R` have connected real points,
`𝔥` be a θ-stable Cartan subalgebra of split rank `0`, `P` a positive system of its roots (as in
`DiscreteSeriesCartanDataStatement`), and `⁰G` be connected. If `δ` is a
nondegenerate limit of discrete series modulo `A_G` with `A_G` acting by `χ⁻¹`
(`IsNondegenerateLimitModuloSplit`), then there are a Lie subalgebra `𝔱` of the Lie algebra of
the identity component of `⁰G` contained in `𝔥`, a linear form `λ₀` and a set of forms `Δ⁺` on
`𝔱`, and a positive system `P₀` of the roots of `𝔥` such that the restriction of `δ` to the
identity component of `⁰G` is the limit of discrete series of data `(𝔱, λ₀, Δ⁺)`
(`IsLimitOfDiscreteSeries`, which includes that `𝔱` is a compact Cartan subalgebra and `Δ⁺` a
positive system of its roots), and `Δ⁺` consists of the restrictions to `𝔱` of the roots in
`P₀`. -/
def LimitOfDiscreteSeriesCartanDataStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  let R₀ := R.zeroReductive hR
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
    (ConnectedSpace R.zeroGroup →
      ∀ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ),
      R.IsNondegenerateLimitModuloSplit hR χ δ →
      ∃ (𝔱 : LieSubalgebra ℝ R₀.identityComponent.lieAlgebra) (lam₀ : 𝔱 →ₗ[ℝ] ℂ)
        (Δ : Set (𝔱 →ₗ[ℝ] ℂ)),
        R₀.identityComponent.IsLimitOfDiscreteSeries 𝔱 lam₀ Δ
          ((δ.restrict R.zeroGroup).restrict (Subgroup.connectedComponentOfOne R.zeroGroup)) ∧
        (∀ X : 𝔱, ∃ Y : 𝔥,
          ((X : R₀.identityComponent.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸)) ∧
        ∃ P₀ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P₀ ∧
          ∀ α' : 𝔱 →ₗ[ℝ] ℂ, α' ∈ Δ ↔ ∃ α ∈ P₀, ∀ (X : 𝔱) (Y : 𝔥),
            ((X : R₀.identityComponent.lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) →
              α' X = α Y)

/-- **Part (a) of `DiscreteSeriesCartanCharacterStatement` for disconnected `⁰G`** (compare
Knapp 1986, §XII.8, Proposition 12.32 and (12.78), printed pp. 470–471, for the groups `M`):
`DiscreteSeriesCartanExpansionStatement` with the additional hypothesis that `⁰G` is not
connected. Under the hypotheses of `DiscreteSeriesCartanCharacterStatement`, if `⁰G` is not
connected, then for every discrete series or nondegenerate limit of discrete series `δ` modulo
`A_G` and every regular character function `Θ` of `δ`,
`Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` for some genuine character `η` of the ρ-cover and
some `c ∈ ℂ`. -/
def DiscreteSeriesCartanExpansionDisconnectedStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
  ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure →
    (¬ ConnectedSpace R.zeroGroup →
      ∀ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ),
      (R.IsDiscreteSeriesModuloSplit μ χ δ ∨ R.IsNondegenerateLimitModuloSplit hR χ δ) →
      IsRegularCharacterFunction (R := R) δ χ μ Θ →
      ∃ (η : R.rhoCover 𝔥 P →* ℂˣ) (c : ℂ),
        R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η c)

/-- **Part (a) from its connected and disconnected cases**: parts (a′) and (a″) of
`DiscreteSeriesCartanCharacterStatement`, the existence of the data they need
(`DiscreteSeriesCartanDataStatement`, `LimitOfDiscreteSeriesCartanDataStatement`) and part (a)
for disconnected `⁰G` (`DiscreteSeriesCartanExpansionDisconnectedStatement`), at the same
universes, imply part (a), `DiscreteSeriesCartanExpansionStatement`. -/
def DiscreteSeriesCartanExpansionReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  DiscreteSeriesCartanParameterNumeratorStatement.{u, v, w} R →
  LimitOfDiscreteSeriesCartanNumeratorStatement.{u, v, w} R →
  DiscreteSeriesCartanDataStatement.{u, v, w} R →
  LimitOfDiscreteSeriesCartanDataStatement.{u, v, w} R →
  DiscreteSeriesCartanExpansionDisconnectedStatement.{u, v, w} R →
    DiscreteSeriesCartanExpansionStatement.{u, v, w} R

/-- **The parametrization of the discrete series gives their data on `𝔥`**: the parametrization
of the discrete series of connected `⁰G` by regular parameters on every compact Cartan
subalgebra (`DiscreteSeriesParametrizationStatement`) implies
`DiscreteSeriesCartanDataStatement`, at the same universes. -/
def DiscreteSeriesCartanDataReductionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  DiscreteSeriesParametrizationStatement.{u, v, w} R →
    DiscreteSeriesCartanDataStatement.{u, v, w} R

end Langlands.RealReductive
