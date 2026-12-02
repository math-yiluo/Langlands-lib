import Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderGeneralPositionStatement
import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement
import Langlands.Global.AdelicStandardBruhatConstantTerm

/-! # The main part and the remainder as sums of Bruhat summands at regular parameters

Lapid (2011, §6, pp.321–322) writes the constant term along `Q` of the Eisenstein series
`E_P(φ, λ)` as the sum `∑_{w ∈ _QΩ_P} E^Q_{Q_w}(M(w, λ)φ_{P_w}, wλ)` over the cells of
`Q \ G / P` (Proposition 4), and splits it as `M_Q(φ, λ) + ℰ_Q(φ, λ)` (formula (12)), where the
main part `M_Q` is the sum over the cells `w ∈ Ω(P; Q)` with `w M_P w⁻¹ ⊆ M_Q`.

* `EisensteinPartsBruhatIdentificationStatement`: for the Eisenstein families
  `E = ∑_l b_l E_P(v_l)` and the expansions `∑_l b_l M(w_t, λ) v_l = ∑_a coeff S t a · ψ S t a`
  of `EisensteinConstantTermPartsStatement`, the main part
  `∑_{S ⊆ SQ} ∑_{t reduced} ∑_a coeff S t a λ · Erel SQ S t a (w_t λ)`, built from any functions
  `Erel` that agree with the convergent relative Eisenstein series on a regular region, is the
  sum of the Bruhat summands of the full-source cells of standard Bruhat data for `(P, Q)` at
  sufficiently regular `λ`, and the remainder is the sum over the other cells. This file states
  it and does not prove it. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  ArthurTruncation ArthurParabolicSpaces Langlands.Aubert.General.RationalPointFamily
  StandardParabolicFamily

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

/-- **Main part and remainder as sums of Bruhat summands at regular parameters** (Lapid 2011,
§6: Proposition 4, p.321, and (12), p.322).

Fix the group data, the canonical standard parabolic family `𝓕`, a maximal compact subgroup `K`
of `G(𝔸)` with the Iwasawa property for every standard parabolic, reflection data `D` and Levi
retractions `π S`. Take, as in `EisensteinConstantTermPartsStatement`:

* a family `E` of functions with `E(λ) = ∑_l b_l(λ) E_P(v_l, λ)` on a regular region, for
  square-integrable `v_l` on `P = P_J`;
* rational points `w S t` with Levi maps `cw S t` (`IsWeylConjugation`: `w_t M_P w_t⁻¹ = M_S`)
  whose parameter maps `wpar S t` are distinct and exhaust `weylParameterSet`;
* functions `ψ S t a` and scalars `coeff S t a λ` with
  `∑_l b_l(λ) M(w_t, λ) v_l = ∑_a coeff S t a λ · ψ S t a` on a regular region;
* functions `Erel SQ S t a` that, for `P_S ⊆ P_SQ`, are the absolutely summable relative
  Eisenstein series `E^{P_SQ}_{P_S}(ψ S t a, μ)` (for every `NestedLeviParabolic` presentation of
  `P_S` in `P_SQ`) whenever `μ` is sufficiently regular for the intrinsic root presentation of
  `P_S ∩ M_SQ` in `M_SQ`.

For `Q = P_SQ` let `φM SQ λ = ∑_{S ⊆ SQ} ∑_{t reduced for Q} ∑_a coeff S t a λ · Erel SQ S t a (wpar S t λ)`
(with the reducedness filter `IsReduced` of `EisensteinConstantTermPartsStatement`) and
`φE SQ λ = E(λ)_Q − φM SQ λ`. Then for every `SQ ⊆ Δ_0` and all standard Bruhat data `bQ` for
the pair `(P, Q)` there is `R₀` such that at every `R₀`-regular `λ`

* `φM SQ λ = ∑_{w full source} ∑_l b_l(λ) · bQ.summand w (v l) λ`, the sum over the cells `w`
  with `P_w = P` (`bQ.sourceIndex w = idx J`, Lapid's `Ω(P; Q)`), and
* `φE SQ λ = ∑_{w not full source} ∑_l b_l(λ) · bQ.summand w (v l) λ`.

Here `bQ.summand w φ λ` is `E^Q_{Q_w}(M(w, λ)φ_{P_w}, wλ)` as the sum over `Q_w(F) \ Q(F)` of
the intertwining integrals of the cell. -/
def EisensteinPartsBruhatIdentificationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let idx : ArthurTruncation.StandardIndex hG hi ν → StandardIndex F G i ν := fun S =>
    ⟨S.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)⟩
  ∀ [Fintype (relativeWeylGroup 𝓕.i)],
  ∀ (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
  ∀ (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K),
    (∀ L : StandardIndex F G i ν, IsMaximalCompactSubgroup F (𝓕.M L)
      (K.comap (map F (𝓕.M L) G (𝓕.l L ≫ 𝓕.p L)).toMonoidHom)) →
  ∀ (D : RelativeRootReflectionData i),
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (π : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots),
    (∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Standard.leviToParabolic i ν S.roots ≫ π S = 𝟙 (Standard.leviScheme i ν S.roots)) →
  ∀ (J : ArthurTruncation.StandardIndex hG hi ν) (q : ℕ) (v : Fin q → AdelicGroupPoints F G → ℂ)
    (b : Fin q → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
    (E : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →
      AdelicGroupPoints F G → ℂ),
    (∀ l, IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J.roots) (Standard.unipotentToParabolic i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (v l)) →
    (∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      E lam g = ∑ l, b l lam * (hK J).eisensteinSeries (v l) lam g) →
  ∀ (Ω : ArthurTruncation.StandardIndex hG hi ν → Type)
    [∀ S : ArthurTruncation.StandardIndex hG hi ν, Fintype (Ω S)]
    (w : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S →
      (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
    (cw : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S →
      (Standard.leviScheme i ν S.roots ⟶ Standard.leviScheme i ν J.roots)),
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t,
      IsWeylConjugation (Standard.parabolicHom i ν J.roots)
        (Standard.leviToParabolic i ν J.roots) (Standard.parabolicHom i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) (w S t) (cw S t)) →
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, Function.Injective
      (fun t => weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S))) →
    (∀ S : ArthurTruncation.StandardIndex hG hi ν,
      ∀ σ ∈ weylParameterSet (Standard.parabolicHom i ν J.roots)
        (Standard.leviToParabolic i ν J.roots) (Standard.parabolicHom i ν S.roots)
        (Standard.leviToParabolic i ν S.roots) (π S),
      ∃ t, weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S) = σ) →
  ∀ (k : ℕ)
    (ψ : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → Fin k → AdelicGroupPoints F G → ℂ)
    (coeff : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Ω S → Fin k →
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ),
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t, ∃ R : ℝ,
      ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b l lam * (hK J).intertwiningOperator (hK S)
          (Standard.unipotentToParabolic i ν J.roots)
          (Standard.leviToParabolic i ν J.roots) (Standard.unipotentToParabolic i ν S.roots)
          (cw S t) (π S) (w S t) (v l) lam g =
        ∑ a, coeff S t a lam * ψ S t a g) →
  let wpar (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) :
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →ₗ[ℂ]
        ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots) :=
    weylParameter (Standard.leviToParabolic i ν J.roots) (cw S t) (π S)
  let IsReduced (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν)
      (t : Ω S) : Prop :=
    ∀ α ∈ SQ \ S.1, ∀ lam' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots),
      IsStandardRegularParameter D J.roots 0 lam' →
      0 < pair T (restrictToTorus F i ν S.roots (parameterRealPart F _ (wpar S t lam')))
        (corootVector D α)
  ∀ (Erel : Finset (characterLattice T) → ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Ω S → Fin k → ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots) →
        AdelicGroupPoints F G → ℂ),
    (∀ (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S)
        (a : Fin k) (hLJ : idx S ≤ 𝓕.finsetIndex SQ),
      ∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (𝓕.P (idx S)),
        (⟨⟨(𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).T,
            (𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).i,
            (𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).ν,
            (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ).val,
            (𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).f
              (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ)⟩,
          (𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).isCompatible
            (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ)⟩ :
          ParabolicRootPresentation
            ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).p
              (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ))
            ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).l
              (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ))
            ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).a
              (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S) hLJ))).IsRegularParameter
            ((𝓕.intrinsicStandardFamily (𝓕.finsetIndex SQ)).isCompatible
              (𝓕.intrinsicStandardIndex (𝓕.finsetIndex SQ) (idx S)
                hLJ)).splitComponent.1.isSplitSubtorus.1
            𝓕.maximalSplit.isSplitSubtorus.1 R (𝓕.intrinsicNestedParameterEquiv hLJ mu) →
          ∀ np : NestedLeviParabolic 𝓕 (idx S) (𝓕.finsetIndex SQ),
            np.HasSummableRelativeSeries ((hK S).parameterTwist (ψ S t a) mu) ∧
            Erel SQ S t a mu = np.relativeEisensteinSeries ((hK S).parameterTwist (ψ S t a) mu)) →
  let φM (SQ : Finset (characterLattice T))
      (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)) :
      AdelicGroupPoints F G → ℂ :=
    ∑ S : ArthurTruncation.StandardIndex hG hi ν,
      ∑ t ∈ Finset.univ.filter (fun t : Ω S => S.1 ⊆ SQ ∧ IsReduced SQ S t),
        ∑ a, coeff S t a lam • Erel SQ S t a (wpar S t lam)
  let φE (SQ : Finset (characterLattice T))
      (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)) :
      AdelicGroupPoints F G → ℂ :=
    𝓕.constantTerm (𝓕.finsetIndex SQ) (E lam) - φM SQ lam
  ∀ (hKmin : IsIwasawaCompact (𝓕.p (𝓕.indexOfSimpleRoots ∅)) K),
  ∀ SQ ∈ (simpleFinset ν hG hi).powerset,
  ∀ bQ : StandardBruhatConstantTermData 𝓕 (idx J) (𝓕.finsetIndex SQ),
    ∃ R₀ : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R₀ lam →
      φM SQ lam = ∑ x ∈ Finset.univ.filter (fun x : bQ.Index => bQ.sourceIndex x = idx J),
        ∑ l, b l lam • bQ.summand hKmin x (v l) lam ∧
      φE SQ lam = ∑ x ∈ Finset.univ.filter (fun x : bQ.Index => bQ.sourceIndex x ≠ idx J),
        ∑ l, b l lam • bQ.summand hKmin x (v l) lam

end Langlands.Global
