import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicLeadingCuspidalComponents

/-! # Truncated Eisenstein families: the remainder in general position

For the data of `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`, this module states
Lapid's polynomial exponential form of the remainder `R(T) = J(T) - M(T)` at pairs of parameters
in general position, with a bound for the imaginary parts of the exponents: there is a set `Z` of
excluded pairs whose complement is dense in the space of pairs with equal central components, and
on `C ∖ Z` the remainder is a polynomial exponential function of `T` on a translate of the
positive chamber, with a bounded number of exponents counted with multiplicity, real parts in a
fixed finite set of nonzero forms `∑_{α ∈ Δ_0} y_α α` with all `y_α ≤ 0`, and imaginary parts
bounded uniformly for the parameters in the compact set `C`.

* `LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement`: the proposition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

/-- **Lapid 2011, §7 (pp.323–324): the remainder of Proposition 1 for parameters in general
position.**

There is a maximal compact subgroup `K` of `G(𝔸)` with the four conditions of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` such that, for all data of
`LocalTruncatedEisensteinFamilyRemainderPolyExpStatement` (with the same binders), there are a
finite set `A` of nonzero real linear forms `∑_{α ∈ Δ_0} y_α α` on `V T` with all `y_α ≤ 0`, an
integer `l`, a constant `c₀`, a function `bound : V T → ℝ` and a set `Z` of pairs of coordinates
with the following properties. Every pair `x` with equal central components (the difference of
the restrictions of `e J x.1` and `e J' x.2` to the torus lies in the real span of the relative
roots) is a limit of such pairs outside `Z`. For every `x ∈ C` outside `Z` at which no
denominator of the main term vanishes there are exponents `λ_j : V T →ₗ[ℝ] ℂ` whose real parts
lie in `A` and whose imaginary parts satisfy `|Im λ_j(v)| ≤ bound v` for all `v`, and complex
polynomial functions `P_j` of degree at most `deg_j`, with `∑_j (deg_j + 1) ≤ l`, such that the
inner product of the truncations of `E(i e(x.1))` and `E'(i e(x.2))` minus the main term at `T`
equals `∑_j P_j(T) e^{λ_j(T)}` for every `T ∈ V T` with `c₀ < α(T)` for all simple relative
roots `α`. The data `A`, `l`, `c₀`, `bound` and `Z` do not depend on `x`. -/
def LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i),
    IsGenericCocharacter i ν →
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
  let μQ : Measure (NormOneRationalQuotient F G) :=
    LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G) μ₁
  let ΛE (Tp : V T) (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (q : NormOneRationalQuotient F G) : ℂ :=
    normOneTruncation hG hi D hK₀ hρ Tp (fun x => E lam x) q.out
  let ΛE' (Tp : V T) (lam' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J'.roots))
      (q : NormOneRationalQuotient F G) : ℂ :=
    normOneTruncation hG hi D hK₀ hρ Tp (fun x => E' lam' x) q.out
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
  ∃ A : Finset (V T →ₗ[ℝ] ℝ),
    (∀ a ∈ A, a ≠ 0 ∧ ∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧
      a = ∑ α ∈ simpleFinset ν hG hi, y α • eval T α) ∧
  ∃ (l : ℕ) (c₀ : ℝ) (bound : V T → ℝ) (Z : Set ((Fin (n J) → ℝ) × (Fin (n J') → ℝ))),
    (∀ x : (Fin (n J) → ℝ) × (Fin (n J') → ℝ),
      restrictToTorus F i ν J.roots (e J x.1) - restrictToTorus F i ν J'.roots (e J' x.2) ∈
        relativeRootSpanReal i →
      x ∈ closure {y : (Fin (n J) → ℝ) × (Fin (n J') → ℝ) |
        restrictToTorus F i ν J.roots (e J y.1) - restrictToTorus F i ν J'.roots (e J' y.2) ∈
          relativeRootSpanReal i ∧ y ∉ Z}) ∧
    ∀ x ∈ C, x ∉ Z →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t t', denom S t t' (imaginaryParameter F _ (e J x.1))
        (imaginaryParameter F _ (e J' x.2)) ≠ 0) →
    ∃ (p : ℕ) (lam : Fin p → V T →ₗ[ℝ] ℂ) (deg : Fin p → ℕ) (P : Fin p → V T → ℂ),
      (∀ j, ∃ a ∈ A, ∀ v, (lam j v).re = a v) ∧
      (∀ j v, |(lam j v).im| ≤ bound v) ∧
      (∀ j, P j ∈ polynomialFunctions (V T) (deg j)) ∧ ∑ j, (deg j + 1) ≤ l ∧
      ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
        (∫ q, ΛE Tp (imaginaryParameter F _ (e J x.1)) q *
            (starRingEnd ℂ) (ΛE' Tp (imaginaryParameter F _ (e J' x.2)) q) ∂μQ) -
          mainTerm Tp (imaginaryParameter F _ (e J x.1)) (imaginaryParameter F _ (e J' x.2)) =
        ∑ j, P j Tp * Complex.exp (lam j Tp)

end Langlands.Global
