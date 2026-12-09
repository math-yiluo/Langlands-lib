import Langlands.Representation.RealReductive.CompactCentreTraceTransfer
import Langlands.Representation.RealReductive.DiscreteSeriesParameter
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.LimitOfDiscreteSeries
import Langlands.Representation.RealReductive.OrbitalIntegral

/-!
# Characters of discrete series and their limits on a compact Cartan subgroup

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with connected real points, a
θ-stable Cartan subalgebra `𝔥` of split rank `0` with Cartan subgroup `B = R.cartanSubgroup 𝔥`
of `⁰G`, and a positive system `P` with ρ-cover `B̃ = R.rhoCover 𝔥 P`, this module defines

* `R.IsDiscreteSeriesModuloSplit μ χ δ`: `δ` is a discrete series of `G` modulo `A_G` on which
  `A_G` acts by `χ⁻¹`;
* `R.IsNondegenerateLimitModuloSplit hR χ δ`: `A_G` acts on `δ` by `χ⁻¹` and the restriction
  of `δ` to `⁰G` is a nondegenerate limit of discrete series of `⁰G`;
* `R.IsGenuineRhoCoverCharacter 𝔥 P η`: `η` is a continuous character of `B̃` with
  `η(h, −z) = −η(h, z)`;
* `R.rhoCoverWeylTranslate 𝔥 n P P' F`: the translate `w · F` of a function on `B̃` by the
  class `w` of an element `n` of the normalizer of `B`, for `P' = n · P`;
* `R.IsWeylAlternatingExpansion 𝔥 P Θ η c`:
  `Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on the regular points of `B̃`;
* `R.IsRhoCoverCoefficient 𝔥 P Θ η c`: `c` is the coefficient of `η` in `Δ Θ`;
* `R.IsRhoCoverDifferential 𝔥 P η λ`: `λ` is a differential of the character `η`;
* `R.HasSignedCartanNumerator 𝔥 P₀ P Θ λ`: the expansion with `c = (−1)^q ε_I(P₀, P)` for a
  genuine character of differential `λ`;

and states `DiscreteSeriesCartanCharacterStatement` (Harish-Chandra 1966, §41, Theorem 16,
printed p. 96; Knapp 1986, Theorem 12.7, printed p. 436, and Theorem 12.26 with its proof,
printed pp. 460–467).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open MeasureTheory
open scoped Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-! ## Discrete series and nondegenerate limits modulo `A_G` -/

/-- **A discrete series of `G` modulo `A_G`** (design note, S6.5): `δ` is irreducible, satisfies
`IsDiscreteSeries` for the Haar measure `μ` of `⁰G`, and `A_G` acts on it by the inverse of the
continuous character `χ`. -/
def IsDiscreteSeriesModuloSplit (μ : Measure R.zeroGroup) (χ : R.splitComponent →* ℂˣ)
    (δ : HilbertRepresentation.{v, w} G) : Prop :=
  δ.IsIrreducible ∧ IsDiscreteSeries R δ μ ∧ Continuous χ ∧
    ∀ (a : R.splitComponent) (x : δ.Space), δ.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x

/-- **A nondegenerate limit of discrete series modulo `A_G`**: `A_G` acts on `δ` by the inverse
of the continuous character `χ`, and the restriction of `δ` to `⁰G` is a nondegenerate limit of
discrete series (`IsNondegenerateLimit`) for the real reductive structure
`R.zeroReductive hR` on `⁰G`. -/
def IsNondegenerateLimitModuloSplit (hR : R.IsInnerType) (χ : R.splitComponent →* ℂˣ)
    (δ : HilbertRepresentation.{v, w} G) : Prop :=
  Continuous χ ∧
    (∀ (a : R.splitComponent) (x : δ.Space), δ.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) ∧
    (R.zeroReductive hR).IsNondegenerateLimit (δ.restrict R.zeroGroup)

/-! ## Characters of the ρ-cover -/

section Cover

variable (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

/-- **Genuine characters of the ρ-cover**: continuous homomorphisms `η : B̃ → ℂˣ` with
`η(h, −z) = −η(h, z)`, that is, `η(1, −1) = −1`. -/
def IsGenuineRhoCoverCharacter (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (η : R.rhoCover 𝔥 P →* ℂˣ) : Prop :=
  Continuous η ∧
    ∀ x y : R.rhoCover 𝔥 P,
      (y : R.cartanSubgroup 𝔥 × ℂˣ).1 = (x : R.cartanSubgroup 𝔥 × ℂˣ).1 →
      (y : R.cartanSubgroup 𝔥 × ℂˣ).2 = -(x : R.cartanSubgroup 𝔥 × ℂˣ).2 →
      η y = -η x

/-- **The Weyl translate** `(w · F)(h, z) = F(n⁻¹ h n, z ξ_{ρ'−ρ}(h))` of a function `F` on the
ρ-cover of `P`, for `n` in the normalizer of `B` with class `w` and `P' = n · P`
(`IsConjugatePositiveSystem`): `(h, z) ↦ (h, z ξ_{ρ'−ρ}(h))` (`rhoCoverTransfer`) maps the
ρ-cover of `P` to that of `P'`, and `(h, z) ↦ (n⁻¹ h n, z)` maps the ρ-cover of `P'` back to that
of `P`. For the character `ξ_λ(h, z) = z ξ_{λ−ρ}(h)` the translate is `ξ_{n·λ}`. -/
def rhoCoverWeylTranslate (n : R.zeroGroup) (P P' : Finset (𝔥 →ₗ[ℝ] ℂ))
    (F : R.rhoCover 𝔥 P → ℂ) (x : R.rhoCover 𝔥 P) : ℂ :=
  R.rhoCoverExtend 𝔥 P F
    (n⁻¹ * ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) * n,
      (((R.rhoCoverTransfer 𝔥 P P' (x : R.cartanSubgroup 𝔥 × ℂˣ)).2 : ℂˣ) : ℂ))

/-- **The alternating Weyl expansion** `Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on the regular
points of the ρ-cover of `P`, with `Δ = R.weylDenominator 𝔥 P` and `W(⁰G, B) =
R.cartanWeylGroup 𝔥`: there are functions `η_w` and `ε(w)` on `W(⁰G, B)` such that for every
`n` in the normalizer of `B` and `P' = n · P`, `ε` at the class of `n` is the imaginary
signature `ε_I = R.imaginarySignature 𝔥 P P'` and `η_w` at the class of `n` is the translate
`n · η` (`rhoCoverWeylTranslate`), and `Δ(x) Θ(h) = c Σ_w ε(w) η_w(x)` at every regular
`x = (h, z)` (`finsum`; `W(⁰G, B)` is finite). -/
def IsWeylAlternatingExpansion (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (Θ : R.zeroGroup → ℂ)
    (η : R.rhoCover 𝔥 P →* ℂˣ) (c : ℂ) : Prop :=
  ∃ (ηW : R.cartanWeylGroup 𝔥 → R.rhoCover 𝔥 P → ℂ) (ε : R.cartanWeylGroup 𝔥 → ℂ),
    (∀ (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
        (P' : Finset (𝔥 →ₗ[ℝ] ℂ)), R.IsConjugatePositiveSystem 𝔥 (n : R.zeroGroup) P P' →
      ε (n : R.cartanWeylGroup 𝔥) = R.imaginarySignature 𝔥 P P' ∧
        ηW (n : R.cartanWeylGroup 𝔥) =
          R.rhoCoverWeylTranslate 𝔥 (n : R.zeroGroup) P P' (fun y => ((η y : ℂˣ) : ℂ))) ∧
    ∀ x ∈ R.rhoCoverRegularSet 𝔥 P,
      R.weylDenominator 𝔥 P x *
          Θ (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) : R.zeroGroup) =
        c * ∑ᶠ w : R.cartanWeylGroup 𝔥, ε w * ηW w x

/-- **The coefficient of a character in `Δ Θ`**: on the regular points of the ρ-cover of `P`,
`Δ Θ = c η + Σ_{η' ∈ s} a(η') η'` for a finite set `s` of continuous characters not containing
`η`. For continuous `η`, distinct continuous characters being linearly independent on the dense
set of regular points, at most one `c` qualifies. -/
def IsRhoCoverCoefficient (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (Θ : R.zeroGroup → ℂ)
    (η : R.rhoCover 𝔥 P →* ℂˣ) (c : ℂ) : Prop :=
  ∃ (s : Finset (R.rhoCover 𝔥 P →* ℂˣ)) (a : (R.rhoCover 𝔥 P →* ℂˣ) → ℂ),
    η ∉ s ∧ (∀ η' ∈ s, Continuous η') ∧
    ∀ x ∈ R.rhoCoverRegularSet 𝔥 P,
      R.weylDenominator 𝔥 P x *
          Θ (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) : R.zeroGroup) =
        c * ((η x : ℂˣ) : ℂ) + ∑ η' ∈ s, a η' * ((η' x : ℂˣ) : ℂ)

/-- **The differential of a character of the ρ-cover**: `η(x · exp~ Y) = η(x) e^{λ(Y)}` for
every `x` in the ρ-cover and `Y ∈ 𝔥 ∩ ⁰𝔤`, where `x · exp~ Y = (h exp Y, z e^{ρ(Y)})` is
`rhoCoverCurve`. Only the restriction of `λ` to `𝔥 ∩ ⁰𝔤` is determined. -/
def IsRhoCoverDifferential (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (η : R.rhoCover 𝔥 P →* ℂˣ)
    (lam : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  ∀ (x : R.rhoCover 𝔥 P) (Y : R.cartanZeroLieAlgebra 𝔥),
    R.rhoCoverExtend 𝔥 P (fun y => ((η y : ℂˣ) : ℂ))
        (R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) Y) =
      ((η x : ℂˣ) : ℂ) * Complex.exp (lam (R.cartanZeroToCartan 𝔥 Y))

/-- **The signed numerator on the compact Cartan subgroup**: for positive systems `P₀` and `P`
and a form `λ` on `𝔥`, some genuine character `η` of the ρ-cover of `P` with differential `λ`
satisfies `Δ Θ = (−1)^q ε_I(P₀, P) Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on the regular points, where
`q = (dim 𝔭 − dim 𝔞_G)/2` and `ε_I(P₀, P) = R.imaginarySignature 𝔥 P₀ P`. -/
def HasSignedCartanNumerator (P₀ P : Finset (𝔥 →ₗ[ℝ] ℂ)) (Θ : R.zeroGroup → ℂ)
    (lam : 𝔥 →ₗ[ℝ] ℂ) : Prop :=
  ∃ η : R.rhoCover 𝔥 P →* ℂˣ,
    R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsRhoCoverDifferential 𝔥 P η lam ∧
      R.IsWeylAlternatingExpansion 𝔥 P Θ η
        ((-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2) *
          R.imaginarySignature 𝔥 P₀ P)

end Cover

end RealReductiveGroup

open RealReductiveGroup

/-- **Characters of discrete series and of their limits on a compact Cartan subgroup**
(Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp 1986, Theorem 12.7, printed p. 436,
and §XII.7, Theorem 12.26 and its proof, printed pp. 460–467; Knapp–Zuckerman 1982, Part II,
§12, printed p. 473). Let `R`
have connected real points (so `R` is of inner type, `connectedRealPointsInnerType`, and
`R₀ = R.zeroReductive` is the real reductive structure on `⁰G`), `𝔥` a θ-stable Cartan
subalgebra of split rank `0` with Cartan subgroup `B`, `P` a positive system with ρ-cover `B̃`,
`μ` a Haar measure on `⁰G` and `q = ½ dim(⁰G/K)`. Call `δ` *admissible* for `χ` if it is a
discrete series of `G` modulo `A_G` or a nondegenerate limit of discrete series modulo `A_G`, with
`A_G` acting by `χ⁻¹`. Then:

(a) for every admissible `δ` and regular character function `Θ` of `δ` for `χ` and `μ`,
`Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on the regular points of `B̃` for some genuine
character `η` of `B̃` and some `c ∈ ℂ`;

(a′) let `⁰G` be connected, `A_G` act on `δ` by `χ⁻¹` for a continuous `χ`, and `Θ` be a regular
character function of `δ`. If the restriction of `δ` to `⁰G` is the discrete series of regular
parameter `λ₀` on a compact Cartan subalgebra `𝔱 ⊆ 𝔥` of `⁰𝔤` (`IsDiscreteSeriesOfParameter` for
`R₀`), and the positive system of `λ₀` is the restriction to `𝔱` of a positive system `P₀` of
`𝔥`, then the expansion of (a) holds with `c = (−1)^q ε_I(P₀, P)` (`imaginarySignature`;
`c = (−1)^q` for `P = P₀`) and a genuine `η` whose differential restricts to `λ₀` on `𝔱`
(`HasSignedCartanNumerator`);

(a″) let `⁰G` be connected, `δ` admissible (as in (a)) and `Θ` a regular character function of
`δ`. If the restriction of `δ` to the identity component of `⁰G` is the limit of discrete series
`π(λ₀, Δ⁺)` of data `(𝔱, λ₀, Δ⁺)` (`IsLimitOfDiscreteSeries` for the identity component of
`R₀`) with `𝔱 ⊆ 𝔥`, and `Δ⁺` is the restriction to `𝔱` of the positive system `P₀` of `𝔥`, the
conclusion of (a′) holds. Admissibility excludes the translates that vanish (Knapp 1986,
Theorem 12.26 (b));

(b) let `η` be a genuine character of `B̃`. If some `w ∈ W(⁰G, B)` with `ε_I(w) = −1` fixes `η`,
the coefficient of `η` in `Δ Θ` is `0` for every admissible `δ` and every regular character
function `Θ` of `δ`. Otherwise `η` has a nonzero coefficient in `Δ Θ` for some admissible `δ`
and some regular character function `Θ` of `δ`, where `δ` is a discrete series modulo `A_G` if
the differential of `η` is regular and a nondegenerate limit modulo `A_G` if it is singular. -/
def DiscreteSeriesCartanCharacterStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ hconn : R.IsConnectedRealPoints,
  let hR : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hconn
  let R₀ := R.zeroReductive hR
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsEllipticCartan 𝔥 →
  ∀ P : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P →
  ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure →
    -- (a) the alternating Weyl expansion
    (∀ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ),
      (R.IsDiscreteSeriesModuloSplit μ χ δ ∨ R.IsNondegenerateLimitModuloSplit hR χ δ) →
      IsRegularCharacterFunction (R := R) δ χ μ Θ →
      ∃ (η : R.rhoCover 𝔥 P →* ℂˣ) (c : ℂ),
        R.IsGenuineRhoCoverCharacter 𝔥 P η ∧ R.IsWeylAlternatingExpansion 𝔥 P Θ η c) ∧
    -- (a′) connected `⁰G`: the discrete series of regular parameter `λ₀` and the sign `(−1)^q`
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
          R.HasSignedCartanNumerator 𝔥 P₀ P Θ lam) ∧
    -- (a″) connected `⁰G`: the limit `π(λ₀, Δ⁺)` of an admissible `δ` and the sign `(−1)^q`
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
          R.HasSignedCartanNumerator 𝔥 P₀ P Θ lam) ∧
    -- (b) characters fixed by an element of imaginary signature `−1` never occur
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
        R.IsRhoCoverCoefficient 𝔥 P Θ η 0) ∧
    -- (b) every other genuine character occurs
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

end Langlands.RealReductive
