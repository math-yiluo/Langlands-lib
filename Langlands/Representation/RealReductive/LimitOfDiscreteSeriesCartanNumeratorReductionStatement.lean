import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Part (a″) of `DiscreteSeriesCartanCharacterStatement` from the character formula of a limit

`LimitOfDiscreteSeriesCartanNumeratorStatement R` (part (a″) of item S14.5 of the design note
`notes/representation/real-reductive-groups-design.md`) concerns a discrete series or a
nondegenerate limit of discrete series `δ` modulo `A_G` of a group `G` with connected real
points and connected `⁰G`, whose restriction to the identity component of `⁰G` is the limit
`π(λ₀, Δ⁺)` of data `(𝔱, λ₀, Δ⁺)` (Knapp 1986, §XII.7, Theorem 12.26 and its proof, printed
pp. 460–467). This module splits it into three statements and a reduction:

* `RealReductiveGroup.IsCompactCartanCharacterFormula R 𝔱 λ Δ Θ`: the character formula of
  `IsDiscreteSeriesCharacterFormula` with the positive system `Δ` given explicitly instead of
  being the positive system of the regular form `λ`;
* `LimitOfDiscreteSeriesCompactCartanCharacterStatement R`: the character formula of a limit
  on the compact Cartan subgroup (Knapp 1986, Theorem 12.26 and the proof of its part (a)):
  for a connected group `G`, every regular character function of
  a limit of discrete series of data `(𝔱, λ, Δ)` satisfies
  `IsCompactCartanCharacterFormula 𝔱 λ Δ`;
* `IdentityComponentRegularCharacterTransferStatement R`: a regular character function of a
  representation `δ` of `G` on which `A_G` acts by a character, read on the identity component
  of a connected `⁰G`, is a regular character function of the restriction of `δ`;
* `LimitOfDiscreteSeriesNumeratorTranscriptionStatement R`: the formula
  `IsCompactCartanCharacterFormula 𝔱 λ₀ Δ` on the identity component of `⁰G`, read on the
  ρ-cover of the elliptic Cartan subalgebra `𝔥 ⊇ 𝔱` of `𝔤`, is the signed numerator
  `HasSignedCartanNumerator 𝔥 P₀ P`;
* `LimitOfDiscreteSeriesCartanNumeratorReductionStatement R`: the three statements imply
  `LimitOfDiscreteSeriesCartanNumeratorStatement R`.

It also states the forms for groups of split rank at most one:
`LimitOfDiscreteSeriesCartanNumeratorRankOneStatement`,
`LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement` and
`LimitOfDiscreteSeriesCartanNumeratorRankOneReductionStatement`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory
open RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Part (a″) of `DiscreteSeriesCartanCharacterStatement` for groups of split rank at most
one**: if every θ-stable Cartan subalgebra of `R` has split rank at most one
(`HasSplitRankAtMostOne`), then `LimitOfDiscreteSeriesCartanNumeratorStatement R` holds. -/
def LimitOfDiscreteSeriesCartanNumeratorRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → LimitOfDiscreteSeriesCartanNumeratorStatement.{u, v, w} R

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

/-- **The character formula on a compact Cartan subgroup for a parameter `λ` and a positive
system `Δ`** (Knapp 1986, §XII.7, Theorem 12.26 and the proof of its part (a), printed
pp. 460–466, written as in Theorem 12.7 (a), printed p. 436), for a function `Θ` on `⁰G`: there
are functions `ξ` and `d` on
`W = R.compactWeylGroup 𝔥` and `ζ` on forms such that

* each `ξ w` is a continuous character of `B = R.compactCartanSubgroup 𝔥` with differential
  `n · λ − ρ_Δ` and `d w = det(Ad(n)|_𝔥)` for every representative `n ∈ N_{G⁰}(B)` of `w` such
  that `Ad(n)` and `Ad(n)⁻¹` map `𝔥` into itself;
* for `α ∈ Δ`, `ζ α` is the character by which `B` acts on the root space of `−α`
  (`complexAdjoint`);
* for every `g ∈ ⁰G` lying in `B` with `R.IsRegular g`,
  `Θ(g) ∏_{α∈Δ} (1 − ζ_α(g)) = (−1)^q Σ_{w∈W} d(w) ξ_w(g)`, with
  `q = (dim 𝔭 − dim 𝔞_G)/2 = ½ dim(⁰G/K)` (`finprod` and `finsum`).

For a regular `λ` and `Δ = positiveRootsOfForm 𝔥 λ` this is `IsDiscreteSeriesCharacterFormula`
(`isDiscreteSeriesCharacterFormula_iff`). -/
def IsCompactCartanCharacterFormula (lam : 𝔥 →ₗ[ℝ] ℂ) (Δ : Set (𝔥 →ₗ[ℝ] ℂ))
    (Θ : R.zeroGroup → ℂ) : Prop :=
  ∃ (ξ : R.compactWeylGroup 𝔥 → (R.compactCartanSubgroup 𝔥 →* ℂˣ))
    (d : R.compactWeylGroup 𝔥 → ℂ) (ζ : (𝔥 →ₗ[ℝ] ℂ) → (R.compactCartanSubgroup 𝔥 →* ℂˣ)),
    (∀ w, Continuous (ξ w)) ∧
    (∀ (n : weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔥))
        (hn : ∀ X ∈ 𝔥.toSubmodule, R.adjoint (n : G) X ∈ 𝔥.toSubmodule)
        (hn' : ∀ X ∈ 𝔥, R.adjoint (n : G)⁻¹ X ∈ 𝔥),
        R.IsCharacterDifferential 𝔥 (ξ (QuotientGroup.mk n))
          (R.weylAct 𝔥 n hn' lam - rho Δ) ∧
        d (QuotientGroup.mk n) =
          ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ)) ∧
    (∀ α ∈ Δ, ∀ (b : R.compactCartanSubgroup 𝔥),
      ∀ Y ∈ R.rootSpace 𝔥 (-α), R.complexAdjoint (b : G) Y = ((ζ α b : ℂˣ) : ℂ) • Y) ∧
    ∀ (g : R.zeroGroup) (hg : (g : G) ∈ R.compactCartanSubgroup 𝔥), R.IsRegular (g : G) →
      Θ g * ∏ᶠ α ∈ Δ, (1 - ((ζ α ⟨g, hg⟩ : ℂˣ) : ℂ)) =
        (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2) *
          ∑ᶠ w : R.compactWeylGroup 𝔥, d w * ((ξ w ⟨g, hg⟩ : ℂˣ) : ℂ)

/-- Harish-Chandra's formula of parameter `λ` is the formula for `λ` and the positive system
`positiveRootsOfForm 𝔥 λ` of `λ`. -/
theorem isDiscreteSeriesCharacterFormula_iff (lam : 𝔥 →ₗ[ℝ] ℂ) (Θ : R.zeroGroup → ℂ) :
    R.IsDiscreteSeriesCharacterFormula 𝔥 lam Θ ↔
      R.IsCompactCartanCharacterFormula 𝔥 lam (R.positiveRootsOfForm 𝔥 lam) Θ :=
  Iff.rfl

end RealReductiveGroup

/-- **The character of a limit of discrete series on the compact Cartan subgroup** (Knapp 1986,
§XII.7, Theorem 12.26 and the proof of its part (a), printed pp. 460–466: the compact-Cartan
numerator of the discrete series `π_{λ+μ}` of Theorem 12.7 (a), printed p. 436, with its
parameter moved from `λ + μ` to `λ` by the tensoring functor as in Proposition 10.44 (b),
eq. (10.77), printed pp. 379–381; Knapp writes the resulting alternating sum on printed
p. 466). Let `G` be connected, `𝔱` a
compact Cartan subalgebra and `δ` the limit of discrete series of data `(𝔱, λ, Δ)`
(`IsLimitOfDiscreteSeries`: its Harish-Chandra module is Zuckerman's tensoring functor applied
to a discrete series of regular parameter `λ + μ` and a finite-dimensional representation of
lowest weight `−μ`). Then every regular character function `Θ` of `δ`, for a Haar measure `μ`
on `⁰G` and a character `χ` of `A_G`, satisfies the character formula
`IsCompactCartanCharacterFormula 𝔱 λ Δ Θ`: on the regular elements of the compact Cartan
subgroup `B`, `Θ ∏_{α∈Δ} (1 − ξ_{−α}) = (−1)^q Σ_{w ∈ W(G, B)} det(w) ξ_{wλ−ρ_Δ}`. -/
def LimitOfDiscreteSeriesCompactCartanCharacterStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G →
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (lam : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ))
    (δ : HilbertRepresentation.{v, w} G), R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ →
  ∀ (μ : Measure R.zeroGroup) (χ : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ),
    μ.IsHaarMeasure → IsRegularCharacterFunction (R := R) δ χ μ Θ →
    R.IsCompactCartanCharacterFormula 𝔱 lam Δ Θ

/-- **The character formula of a limit of discrete series for the groups of split rank at most
one**: if `R` has connected real points and split rank at most one, then
`LimitOfDiscreteSeriesCompactCartanCharacterStatement` holds for the identity component of
`⁰G` (with its real reductive structure `(R.zeroReductive hR).identityComponent`). -/
def LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement (R : RealReductiveGroup 𝔸 G) :
    Prop :=
  R.HasSplitRankAtMostOne → ∀ hconn : R.IsConnectedRealPoints,
    LimitOfDiscreteSeriesCompactCartanCharacterStatement.{u, v, w}
      (R.zeroReductive (connectedRealPointsInnerType 𝔸 G R hconn)).identityComponent

/-- **Regular character functions on the identity component of a connected `⁰G`**. Let `R`
have connected real points, `R₀ = R.zeroReductive hR` the real reductive structure on `⁰G`,
`⁰G` connected and `μ` a Haar measure on `⁰G`. Let `A_G` act on `δ` by `χ⁻¹` for a continuous
`χ`, and let `Θ` be a regular character function of `δ`. Then the function
`g ↦ Θ(g)` on the group `⁰G'` of the identity component `G' = (⁰G)⁰` (with its real reductive
structure `R₀.identityComponent`) is a regular character function of the restriction of `δ` to
`G'`, for some Haar measure on `⁰G'` and some character of its split component. -/
def IdentityComponentRegularCharacterTransferStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  let R₀ := R.zeroReductive hR
  ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure → ConnectedSpace R.zeroGroup →
    ∀ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ),
      Continuous χ →
      (∀ (a : R.splitComponent) (x : δ.Space), δ.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) →
      IsRegularCharacterFunction (R := R) δ χ μ Θ →
      ∃ (μ' : Measure R₀.identityComponent.zeroGroup)
        (χ' : R₀.identityComponent.splitComponent →* ℂˣ),
        μ'.IsHaarMeasure ∧
        IsRegularCharacterFunction (R := R₀.identityComponent)
          ((δ.restrict R.zeroGroup).restrict (Subgroup.connectedComponentOfOne R.zeroGroup)) χ' μ'
          (fun g => Θ ((g : Subgroup.connectedComponentOfOne R.zeroGroup) : R.zeroGroup))

/-- **The compact Cartan formula on the identity component of `⁰G`, read on the ρ-cover**.
Under the hypotheses of `DiscreteSeriesCartanCharacterStatement` (`R` with connected real
points, `𝔥` θ-stable of split rank `0`, `P` a positive system), with `⁰G` connected: let `𝔱` be
a compact Cartan subalgebra of the Lie algebra of the identity component `G'` of `⁰G` (with its
real reductive structure `R₀.identityComponent`) contained in `𝔥`, `Δ` a positive system of
the roots of `𝔱` that is the restriction to `𝔱` of a positive system `P₀` of `𝔥`, and `Θ` a
function on `⁰G` such that `g ↦ Θ(g)` on `⁰G'` satisfies
`IsCompactCartanCharacterFormula 𝔱 λ₀ Δ`. Then
`Δ Θ = (−1)^q ε_I(P₀, P) Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on the regular points of the ρ-cover
of `P` for a genuine `η` whose differential restricts to `λ₀` on `𝔱`
(`HasSignedCartanNumerator`). -/
def LimitOfDiscreteSeriesNumeratorTranscriptionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  let R₀ := R.zeroReductive hR
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
    (ConnectedSpace R.zeroGroup →
      ∀ (Θ : R.zeroGroup → ℂ) (𝔱 : LieSubalgebra ℝ R₀.identityComponent.lieAlgebra)
        (lam₀ : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ)),
        R₀.identityComponent.IsCompactCartan 𝔱 →
        R₀.identityComponent.IsPositiveSystem 𝔱 Δ →
        R₀.identityComponent.IsCompactCartanCharacterFormula 𝔱 lam₀ Δ
          (fun g => Θ ((g : Subgroup.connectedComponentOfOne R.zeroGroup) : R.zeroGroup)) →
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

/-- **Part (a″) from the character formula of the limits**: for `R`, if
`LimitOfDiscreteSeriesCompactCartanCharacterStatement` holds for the identity component of
`⁰G` (whenever `R` has connected real points), and
`IdentityComponentRegularCharacterTransferStatement R` and
`LimitOfDiscreteSeriesNumeratorTranscriptionStatement R` hold, then
`LimitOfDiscreteSeriesCartanNumeratorStatement R` holds. -/
def LimitOfDiscreteSeriesCartanNumeratorReductionStatement (R : RealReductiveGroup 𝔸 G) :
    Prop :=
  (∀ hconn : R.IsConnectedRealPoints,
    LimitOfDiscreteSeriesCompactCartanCharacterStatement.{u, v, w}
      (R.zeroReductive (connectedRealPointsInnerType 𝔸 G R hconn)).identityComponent) →
  IdentityComponentRegularCharacterTransferStatement.{u, v, w} R →
  LimitOfDiscreteSeriesNumeratorTranscriptionStatement R →
  LimitOfDiscreteSeriesCartanNumeratorStatement.{u, v, w} R

/-- **Part (a″) for split rank at most one from the character formula of the limits**: for
`R`, `LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement R`,
`IdentityComponentRegularCharacterTransferStatement R` and
`LimitOfDiscreteSeriesNumeratorTranscriptionStatement R` imply
`LimitOfDiscreteSeriesCartanNumeratorRankOneStatement R`. -/
def LimitOfDiscreteSeriesCartanNumeratorRankOneReductionStatement
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement.{u, v, w} R →
  IdentityComponentRegularCharacterTransferStatement.{u, v, w} R →
  LimitOfDiscreteSeriesNumeratorTranscriptionStatement R →
  LimitOfDiscreteSeriesCartanNumeratorRankOneStatement.{u, v, w} R

end Langlands.RealReductive
