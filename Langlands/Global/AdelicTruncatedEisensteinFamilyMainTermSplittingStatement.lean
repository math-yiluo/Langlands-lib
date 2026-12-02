import Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderGeneralPositionStatement
import Langlands.Global.AdelicRegularizedTruncatedInnerProductPolyExpStatement

/-! # Truncated Eisenstein families: splitting off the main term in general position

For the data of `LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement`, this module
states the input of Lapid's first limit argument (2011, §7, pp.323–324) that comes from §6: at
pairs of imaginary parameters in general position, the constant terms of the two Eisenstein
families split as `E_Q = M_Q + ℰ_Q` (Lapid (12)), the three cross pairs `(M_Q, ℰ'_Q)`,
`(ℰ_Q, M'_Q)`, `(ℰ_Q, ℰ'_Q)` have exponents with real parts in a fixed finite set of nonzero
nonpositive combinations of simple roots and bounded imaginary parts (Corollary 2 and Lemma 6),
and the regularized integrals `I_Q(M_Q, M'_Q, τ̂_Q, T, 0)` exist and their alternating sum is the
main term (Proposition 5 and the computation of `J_1(T, 0)`).

* `LocalTruncatedEisensteinFamilyMainTermSplittingStatement`: the proposition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

/-- **Lapid 2011, §6 (12), Lemma 6, Corollary 2, Proposition 5 and §7 (p.324): the splitting of
the constant terms of two Eisenstein families into main parts and remainders, at pairs of
imaginary parameters in general position.**

There is a maximal compact subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` such that, for all data of
`LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement` (with the same binders, and the
canonical standard parabolic family `𝓕`), there are a finite set `A₀` of nonzero real linear
forms `∑_{α ∈ Δ_0} y_α α` on `V T` with all `y_α ≤ 0`, bounds `bnd` (number of exponents) and
`nd` (degrees), a constant `c₀`, a function `bound₀ : V T → ℝ` and a set `Z` of pairs of
coordinates, with the following properties. Every pair `x` with equal central components is a
limit of such pairs outside `Z`. Let `x ∈ C` lie outside `Z`, with no denominator of the main
term vanishing at `λ = i e(x.1)`, `λ' = i e(x.2)`. Then `E(λ)` and `E'(λ')` are automorphic forms
on `G(F) \ G(𝔸)` (for `rho` and `K_∞ = K ∩ G(F_∞)`), and there are, for every standard
parabolic `Q` (with `Δ_0^Q = SQ`), functions `M_Q`, `ℰ_Q`, `M'_Q`, `ℰ'_Q` in `𝒜_Q` with
`E(λ)_Q = M_Q + ℰ_Q` and `E'(λ')_Q = M'_Q + ℰ'_Q`, whose constant terms along every standard
parabolic `P_S ⊆ Q` are sums of at most `bnd` functions with generalized unnormalized exponents
and polynomial degrees at most `nd` (`HasPolynomialOrbit`), such that:

* for the three cross pairs `(M_Q, ℰ'_Q)`, `(ℰ_Q, M'_Q)`, `(ℰ_Q, ℰ'_Q)` and every pair `(ν, ν')`
  of such exponents along the same `P_S ⊆ Q`, the form
  `truncatedInnerProductExponent S ν ν'` has real part in `A₀` and imaginary part bounded by
  `bound₀`;
* for every `T ∈ 𝔞_0` with `c₀ < α(T)` for all simple relative roots `α`, the meromorphic
  continuation of every `I_Q(M_Q, M'_Q, τ̂_Q, T, ·)` has a value `v_Q` at `ω = 0`
  (`HasRegularizedTruncatedInnerProduct`), and
  `∑_Q (−1)^{|Δ_0| − |Δ_0^Q|} v_Q` is the main term of
  `LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement` at `T`, `λ`, `λ'`.

The data `A₀`, `bnd`, `nd`, `c₀`, `bound₀` and `Z` do not depend on `x`. -/
def LocalTruncatedEisensteinFamilyMainTermSplittingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  ∃ K : Subgroup (AdelicGroupPoints F G),
    IsMaximalCompactSubgroup F G K ∧
    IsIwasawaCompact (Standard.parabolicHom i ν ∅) K ∧
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K) ∧
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) ∧
  ∀ (D : RelativeRootReflectionData i) (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K),
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (π : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots),
    (∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Standard.leviToParabolic i ν S.roots ≫ π S = 𝟙 (Standard.leviScheme i ν S.roots)) →
  ∀ (μM : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))),
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, (μM S).IsHaarMeasure ∧
      IsIwasawaCompatibleMeasure K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
        (Standard.unipotentToParabolic i ν S.roots) (Standard.leviToParabolic i ν S.roots)
        (μM S)) →
  ∀ (n : ArthurTruncation.StandardIndex hG hi ν → ℕ)
    (e : ∀ S : ArthurTruncation.StandardIndex hG hi ν, (Fin (n S) → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    (β : ∀ S : ArthurTruncation.StandardIndex hG hi ν, (Fin (n S) → ℝ) → ℝ),
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, Continuous (β S) ∧ HasCompactSupport (β S) ∧ ∫ y, β S y = 1) →
  ∀ (m : ℕ) (c : Fin m → V T), LinearIndependent ℝ c →
    Submodule.span ℝ (Set.range c) = relativeCentralDirections i →
  ∀ (μ₁ : Measure (normOneSubgroup F G)), μ₁.IsHaarMeasure →
  ∀ (s : (Fin m → ℝ) → AdelicGroupPoints F G),
    (∀ (y : Fin m → ℝ) (χ : rationalCharacters G),
      characterLog F G (s y) χ =
        pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ k, y k • c k)) →
    (∀ f : C_c(AdelicGroupPoints F G, ℂ),
      ∫ g, f g ∂(Measure.haar : Measure (AdelicGroupPoints F G)) =
        ∫ y, ∫ x, f ((x : AdelicGroupPoints F G) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ))) →
  ∀ (J : ArthurTruncation.StandardIndex hG hi ν) (q : ℕ) (v : Fin q → AdelicGroupPoints F G → ℂ)
    (b : Fin q → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
    (E : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →
      AdelicGroupPoints F G → ℂ)
    (DE : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ l, IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J.roots) (Standard.unipotentToParabolic i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (v l)) →
    (∀ l, IsMeromorphicInCoordinatesOn (b l) Set.univ) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      E lam g = ∑ l, b l lam * (hK J).eisensteinSeries (v l) lam g) →
  ∀ (Ω : ArthurTruncation.StandardIndex hG hi ν → Type) [∀ S : ArthurTruncation.StandardIndex hG hi ν, Fintype (Ω S)]
    (w : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
    (cw : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S →
      (Standard.leviScheme i ν S.roots ⟶ Standard.leviScheme i ν J.roots)),
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t, IsWeylConjugation (Standard.parabolicHom i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (Standard.parabolicHom i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (w S t) (cw S t)) →
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, Function.Injective
      (fun t => weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S))) →
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, ∀ σ ∈ weylParameterSet (Standard.parabolicHom i ν J.roots)
        (Standard.leviToParabolic i ν J.roots) (Standard.parabolicHom i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) (π S),
      ∃ t, weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S) = σ) →
  ∀ (k : ℕ) (ψ : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → Fin k → AdelicGroupPoints F G → ℂ)
    (coeff : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → Fin k →
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
    (DM : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a,
      IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (ψ S t a)) →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a, IsMeromorphicInCoordinatesOn (coeff S t a) DM) →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t, ∃ R : ℝ,
      ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b l lam * (hK J).intertwiningOperator (hK S)
          (Standard.unipotentToParabolic i ν J.roots)
          (Standard.leviToParabolic i ν J.roots) (Standard.unipotentToParabolic i ν S.roots)
          (cw S t) (π S) (w S t) (v l) lam g =
        ∑ a, coeff S t a lam * ψ S t a g) →
  ∀ (J' : ArthurTruncation.StandardIndex hG hi ν) (q' : ℕ) (v' : Fin q' → AdelicGroupPoints F G → ℂ)
    (b' : Fin q' → ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots) → ℂ)
    (E' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots) →
      AdelicGroupPoints F G → ℂ)
    (DE' : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots))),
    (∀ l, IsSquareIntegrableInducedForm K (hK J').isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J'.roots) (Standard.unipotentToParabolic i ν J'.roots)
      (Standard.leviToParabolic i ν J'.roots) (v' l)) →
    (∀ l, IsMeromorphicInCoordinatesOn (b' l) Set.univ) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E' lam g) DE') →
    (∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J'.roots R lam → ∀ g,
      E' lam g = ∑ l, b' l lam * (hK J').eisensteinSeries (v' l) lam g) →
  ∀ (Ω' : ArthurTruncation.StandardIndex hG hi ν → Type) [∀ S : ArthurTruncation.StandardIndex hG hi ν, Fintype (Ω' S)]
    (w' : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
    (cw' : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S →
      (Standard.leviScheme i ν S.roots ⟶ Standard.leviScheme i ν J'.roots)),
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t, IsWeylConjugation (Standard.parabolicHom i ν J'.roots)
      (Standard.leviToParabolic i ν J'.roots) (Standard.parabolicHom i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (w' S t) (cw' S t)) →
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, Function.Injective
      (fun t => weylParameter (Standard.leviToParabolic i ν J'.roots) (cw' S t) (π S))) →
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, ∀ σ ∈ weylParameterSet (Standard.parabolicHom i ν J'.roots)
        (Standard.leviToParabolic i ν J'.roots) (Standard.parabolicHom i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) (π S),
      ∃ t, weylParameter (Standard.leviToParabolic i ν J'.roots) (cw' S t) (π S) = σ) →
  ∀ (k' : ℕ) (ψ' : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S → Fin k' → AdelicGroupPoints F G → ℂ)
    (coeff' : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω' S → Fin k' →
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots) → ℂ)
    (DM' : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots))),
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a,
      IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (ψ' S t a)) →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a, IsMeromorphicInCoordinatesOn (coeff' S t a) DM') →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t, ∃ R : ℝ,
      ∀ lam, IsStandardRegularParameter D J'.roots R lam → ∀ g,
      ∑ l, b' l lam * (hK J').intertwiningOperator (hK S)
          (Standard.unipotentToParabolic i ν J'.roots)
          (Standard.leviToParabolic i ν J'.roots) (Standard.unipotentToParabolic i ν S.roots)
          (cw' S t) (π S) (w' S t) (v' l) lam g =
        ∑ a, coeff' S t a lam * ψ' S t a g) →
  ∀ (C : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ))), IsCompact C →
    (∀ x ∈ C,
      restrictToTorus F i ν J.roots (e J x.1) - restrictToTorus F i ν J'.roots (e J' x.2) ∈
        relativeRootSpanReal i ∧
      imaginaryParameter F _ (e J x.1) ∈ DE ∩ DM ∧
      imaginaryParameter F _ (e J' x.2) ∈ DE' ∩ DM') →
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let Δ0 := simpleFinset ν hG hi
  let Λ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (t' : Ω' S)
      (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (lam' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots)) :
      ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots) :=
    weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S) lam +
      weylParameter (Standard.leviToParabolic i ν J'.roots) (cw' S t') (π S)
        (parameterConj F _ lam')
  let denom (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (t' : Ω' S)
      (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (lam' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots)) : ℂ :=
    ∏ α ∈ simpleFinset ν hG hi \ S.1,
      complexParameterPairing F _ (Λ S t t' lam lam')
        (toCharacterDual F i ν S.roots (corootVector D α))
  let mainTerm (Tp : V T)
      (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (lam' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots)) : ℂ :=
    ∑ S : ArthurTruncation.StandardIndex hG hi ν, ∑ t : Ω S, ∑ t' : Ω' S,
      (corootCovolume hG hi ν D S (e S) c : ℂ) *
        Complex.exp (complexParameterPairing F _ (Λ S t t' lam lam')
          (toCharacterDual F i ν S.roots Tp)) *
        (∑ a, ∑ b, coeff S t a lam * (starRingEnd ℂ) (coeff' S t' b lam') *
          inducedInnerProduct K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
            (Standard.leviToParabolic i ν S.roots) (μM S) (e S) (β S) (ψ S t a) (ψ' S t' b)) /
        denom S t t' lam lam'
  ∃ A₀ : Finset (V T →ₗ[ℝ] ℝ),
    (∀ a ∈ A₀, a ≠ 0 ∧ ∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧
      a = ∑ α ∈ simpleFinset ν hG hi, y α • eval T α) ∧
  ∃ (bnd nd : ℕ) (c₀ : ℝ) (bound₀ : V T → ℝ) (Z : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ))),
    (∀ x : (Fin (n J) → ℝ) × (Fin (n J') → ℝ),
      restrictToTorus F i ν J.roots (e J x.1) - restrictToTorus F i ν J'.roots (e J' x.2) ∈
        relativeRootSpanReal i →
      x ∈ closure {y : (Fin (n J) → ℝ) × (Fin (n J') → ℝ) |
        restrictToTorus F i ν J.roots (e J y.1) - restrictToTorus F i ν J'.roots (e J' y.2) ∈
          relativeRootSpanReal i ∧ y ∉ Z}) ∧
    ∀ x ∈ C, x ∉ Z →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t t', denom S t t' (imaginaryParameter F _ (e J x.1))
        (imaginaryParameter F _ (e J' x.2)) ≠ 0) →
    𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top (E (imaginaryParameter F _ (e J x.1))) ∧
    𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top (E' (imaginaryParameter F _ (e J' x.2))) ∧
    ∃ (φM φE ψM ψE : Finset (characterLattice T) → AdelicGroupPoints F G → ℂ)
      (kM kE kM' kE' : Finset (characterLattice T) → StandardIndex F G i ν → ℕ)
      (lamM : ∀ SQ S, Fin (kM SQ S) → ComplexCharacterParameter F (𝓕.P S))
      (lamE : ∀ SQ S, Fin (kE SQ S) → ComplexCharacterParameter F (𝓕.P S))
      (lamM' : ∀ SQ S, Fin (kM' SQ S) → ComplexCharacterParameter F (𝓕.P S))
      (lamE' : ∀ SQ S, Fin (kE' SQ S) → ComplexCharacterParameter F (𝓕.P S))
      (fM : ∀ SQ S, Fin (kM SQ S) → AdelicGroupPoints F G → ℂ)
      (fE : ∀ SQ S, Fin (kE SQ S) → AdelicGroupPoints F G → ℂ)
      (fM' : ∀ SQ S, Fin (kM' SQ S) → AdelicGroupPoints F G → ℂ)
      (fE' : ∀ SQ S, Fin (kE' SQ S) → AdelicGroupPoints F G → ℂ),
    (∀ SQ ∈ Δ0.powerset,
      (∀ S, kM SQ S ≤ bnd ∧ kE SQ S ≤ bnd ∧ kM' SQ S ≤ bnd ∧ kE' SQ S ≤ bnd) ∧
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) (φM SQ) ∧
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) (φE SQ) ∧
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) (ψM SQ) ∧
      𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) (ψE SQ) ∧
      𝓕.constantTerm (𝓕.finsetIndex SQ) (E (imaginaryParameter F _ (e J x.1))) =
        φM SQ + φE SQ ∧
      𝓕.constantTerm (𝓕.finsetIndex SQ) (E' (imaginaryParameter F _ (e J' x.2))) =
        ψM SQ + ψE SQ ∧
      ∀ S, S ≤ 𝓕.finsetIndex SQ →
        (∀ j, 𝓕.HasPolynomialOrbit S (lamM SQ S j) nd (fM SQ S j)) ∧
        (∀ j, 𝓕.HasPolynomialOrbit S (lamE SQ S j) nd (fE SQ S j)) ∧
        (∀ j, 𝓕.HasPolynomialOrbit S (lamM' SQ S j) nd (fM' SQ S j)) ∧
        (∀ j, 𝓕.HasPolynomialOrbit S (lamE' SQ S j) nd (fE' SQ S j)) ∧
        𝓕.constantTerm S (φM SQ) = ∑ j, fM SQ S j ∧
        𝓕.constantTerm S (φE SQ) = ∑ j, fE SQ S j ∧
        𝓕.constantTerm S (ψM SQ) = ∑ j, fM' SQ S j ∧
        𝓕.constantTerm S (ψE SQ) = ∑ j, fE' SQ S j ∧
        ∀ ν₁ ν₂ : ComplexCharacterParameter F (𝓕.P S),
          (((∃ j, ν₁ = lamM SQ S j) ∧ ∃ j', ν₂ = lamE' SQ S j') ∨
            ((∃ j, ν₁ = lamE SQ S j) ∧ ∃ j', ν₂ = lamM' SQ S j') ∨
            ((∃ j, ν₁ = lamE SQ S j) ∧ ∃ j', ν₂ = lamE' SQ S j')) →
          (∃ a ∈ A₀, ∀ X : V T,
            (truncatedInnerProductExponent F i ν hG hi hν D S ν₁ ν₂ X).re = a X) ∧
          ∀ X : V T, |(truncatedInnerProductExponent F i ν hG hi hν D S ν₁ ν₂ X).im| ≤ bound₀ X) ∧
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
      ∃ vM : Finset (characterLattice T) → ℂ,
        (∀ SQ ∈ Δ0.powerset,
          HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp (φM SQ) (ψM SQ) 0 (vM SQ)) ∧
        ∑ SQ ∈ Δ0.powerset, (-1 : ℂ) ^ (Δ0.card - SQ.card) * vM SQ =
          mainTerm Tp (imaginaryParameter F _ (e J x.1)) (imaginaryParameter F _ (e J' x.2))

end Langlands.Global
