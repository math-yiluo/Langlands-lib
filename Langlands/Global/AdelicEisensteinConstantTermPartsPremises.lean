import Langlands.Global.AdelicEisensteinConstantTermPartsStatement

/-! # Steps of the splitting of constant terms of Eisenstein series

Six propositions in the setting of `EisensteinConstantTermPartsStatement` (Lapid 2011, §6,
pp.321–323: Proposition 4, (12), (13), Lemma 6 and Corollary 2). They isolate the steps of
Lapid's argument that the Library propositions `RelativeEisensteinImaginaryContinuationStatement`,
`ConstantTermAutomorphyStatement` and `AutomorphicExponentDecompositionStatement` do not cover.
This file states them and does not prove them.

* `EisensteinFamilyImaginaryAutomorphyStatement`: a continued Eisenstein family is automorphic
  at the imaginary points of its domain of holomorphy.
* `EisensteinPartsRegularExpansionStatement`: at regular parameters the constant terms of the
  main part and of the remainder are finite sums of polynomial orbits with the Bruhat labels of
  Lapid's (13).
* `EisensteinPartsConstantTermMeromorphyStatement`: these constant terms are meromorphic in the
  parameter, holomorphic at the imaginary points of `DE ∩ DM`.
* `PolynomialOrbitRegularContinuationStatement`: the exponents of a meromorphic family at a
  point of holomorphy are among the values there of the affine labels of its regular expansion.
* `BruhatLabelRealPartStatement`: Lemma 6, read for the real part of a Bruhat label.
* `BruhatSlopeContractionStatement`: one Hermitian norm on `𝔞_{0,ℂ}^*` for which the linear parts
  `λ ↦ [sλ]_R` of all Bruhat labels are contractions. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces Langlands.Aubert.General.RationalPointFamily
  StandardParabolicFamily

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

/-- **Automorphy of a continued Eisenstein family at imaginary parameters.** For the family
`E(λ) = ∑_l b_l(λ) E_P(v_l, λ)` of `EisensteinConstantTermPartsStatement` (square-integrable
`v_l`, entire `b_l`, `E` meromorphic in coordinates with domain of holomorphy `DE` and equal to the
finite sum of Eisenstein series on a regular region), `E(λ)` is an automorphic form on
`G(F) \ G(𝔸)` at every imaginary `λ ∈ DE`.

Each `E_P(v_l, λ)` is holomorphic on the imaginary axis (Lapid 2011, Proposition 6, p.329) and is
an automorphic form wherever it is regular (Bernstein–Lapid 2024, Theorem 2.3 (1)). -/
def EisensteinFamilyImaginaryAutomorphyStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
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
  ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
    imaginaryParameter F _ x ∈ DE →
    𝓕.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho 𝓕.top
      (E (imaginaryParameter F _ x))

/-- **Regular expansions of the main part and the remainder (Lapid 2011, Proposition 4, p.321;
(12), (13), p.322).** Take the data of `EisensteinConstantTermPartsStatement` and any functions `Erel SQ S t a`
with the properties of the continued relative Eisenstein series `E^Q_{P_S}(ψ S t a, ·)` listed
there, and any standard Bruhat data `bruhat R` for the pairs `(P, R)`. For `Q = P_SQ` put
`M_Q(λ) = ∑_{S ⊆ SQ} ∑_{t reduced for Q} ∑_a coeff S t a λ · Erel SQ S t a (w_t λ)` and
`ℰ_Q(λ) = E(λ)_Q − M_Q(λ)`, for every parameter `λ`.

Then for every standard `R = P_S ⊆ Q` there are a radius `R₀`, a degree `n`, and finitely many
labels `L_k λ + c_k` for `M_Q` and for `ℰ_Q`, such that at every `R₀`-regular `λ` the constant
terms `M_Q(λ)_R` and `ℰ_Q(λ)_R` are sums `∑_k e_k` with `HasPolynomialOrbit R (L_k λ + c_k) n e_k`.
Every label is a Bruhat label `[s(μ + λ)]_R + ρ_R` (formula (13)): `s` is an index of
`bruhat R` (a minimal element of `W_R s W_P`), `μ` a normalized exponent with nonzero component
of the constant term of some `v_l` along the source parabolic `P_s` of the cell, `L_k` is the
slope and `c_k` the offset of the cell at `μ + ρ_{P_s}`. For `M_Q` the cell satisfies
`s M_P s⁻¹ ⊆ M_Q` (every `sβ`, `β ∈ Δ_0^P`, lies in the subgroup generated by `SQ`), for `ℰ_Q`
it does not.

At regular `λ` the relative series converge, `M_Q(λ)` is the sum of the summands
`E^Q_{Q_w}(M(w, λ)φ, wλ)` of Proposition 4 over `w ∈ Ω(P; Q)`, and the constant term along `R`
of the summand of `w ∈ _QΩ_P` is the sum of the summands of the `s ∈ ι_{Q,R}⁻¹(w)` (p.322);
`ι_{Q,R}(s) ∈ Ω(P; Q)` exactly when `s M_P s⁻¹ ⊆ M_Q`. -/
def EisensteinPartsRegularExpansionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let idx : ArthurTruncation.StandardIndex hG hi ν → StandardIndex F G i ν := fun S =>
    ⟨S.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)⟩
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
      AdelicGroupPoints F G → ℂ)
    (DE : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ l, IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J.roots) (Standard.unipotentToParabolic i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (v l)) →
    (∀ l, IsMeromorphicInCoordinatesOn (b l) Set.univ) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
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
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
    (DM : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a,
      IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (ψ S t a)) →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a,
      IsMeromorphicInCoordinatesOn (coeff S t a) DM) →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t, ∃ R : ℝ,
      ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b l lam * (hK J).intertwiningOperator (hK S)
          (Standard.unipotentToParabolic i ν J.roots)
          (Standard.leviToParabolic i ν J.roots) (Standard.unipotentToParabolic i ν S.roots)
          (cw S t) (π S) (w S t) (v l) lam g =
        ∑ a, coeff S t a lam * ψ S t a g) →
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let Δ0 := simpleFinset ν hG hi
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
        AdelicGroupPoints F G → ℂ)
    (DR : Finset (characterLattice T) → ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Ω S → Fin k → Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots))),
    (∀ (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S)
        (a : Fin k) (hLJ : idx S ≤ 𝓕.finsetIndex SQ),
      Set.range (imaginaryParameter F (Standard.parabolicScheme i ν S.roots)) ⊆ DR SQ S t a ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun mu => Erel SQ S t a mu g) (DR SQ S t a)) ∧
      (∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (𝓕.P (idx S)),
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
            Erel SQ S t a mu = np.relativeEisensteinSeries ((hK S).parameterTwist (ψ S t a) mu)) ∧
      ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν S.roots),
        𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ)
          (Erel SQ S t a (imaginaryParameter F _ x))) →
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
  ∀ (bruhat : ∀ R : StandardIndex F G i ν, StandardBruhatConstantTermData 𝓕 (idx J) R),
  ∀ SQ ∈ Δ0.powerset, ∀ S : StandardIndex F G i ν, S ≤ 𝓕.finsetIndex SQ →
    letI := 𝓕.affineP S
    letI := 𝓕.finiteTypeP S
    let IsLabel (L : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →ₗ[ℂ]
        ComplexCharacterParameter F (𝓕.P S)) (c : ComplexCharacterParameter F (𝓕.P S))
        (main : Prop) : Prop :=
      ∃ (s : (bruhat S).Index) (l : Fin q)
        (es : Finset (ComplexCharacterParameter F (𝓕.P ((bruhat S).sourceIndex s))))
        (ec : ComplexCharacterParameter F (𝓕.P ((bruhat S).sourceIndex s)) →
          AdelicGroupPoints F G → ℂ),
        ((∀ β ∈ J.roots, schemeWeylCharacterAction 𝓕.i s.val β ∈
          AddSubgroup.closure (SQ : Set (characterLattice T))) ↔ main) ∧
        𝓕.IsAutomorphicExponentDecomposition hsmooth Kinf rho ((bruhat S).sourceIndex s)
          (𝓕.constantTerm ((bruhat S).sourceIndex s) (v l)) es ec ∧
        ∃ mu ∈ es, ec mu ≠ 0 ∧
          L = ((bruhat S).piece s).exponentSlope ((bruhat S).targetIndex_le s)
            ((bruhat S).targetLeviRetraction s) ∧
          c = ((bruhat S).piece s).exponentOffset ((bruhat S).targetIndex_le s)
            ((bruhat S).targetLeviRetraction s)
            (mu + halfModulusParameter F (𝓕.P ((bruhat S).sourceIndex s)))
    ∃ (R₀ : ℝ) (n : ℕ),
      (∃ (m : ℕ) (L : Fin m → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
          →ₗ[ℂ] ComplexCharacterParameter F (𝓕.P S)) (c : Fin m → ComplexCharacterParameter F
          (𝓕.P S)),
        (∀ j, IsLabel (L j) (c j) True) ∧
        ∀ lam, IsStandardRegularParameter D J.roots R₀ lam →
          ∃ e : Fin m → AdelicGroupPoints F G → ℂ,
            (∀ j, 𝓕.HasPolynomialOrbit S (L j lam + c j) n (e j)) ∧
            𝓕.constantTerm S (φM SQ lam) = ∑ j, e j) ∧
      (∃ (m : ℕ) (L : Fin m → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
          →ₗ[ℂ] ComplexCharacterParameter F (𝓕.P S)) (c : Fin m → ComplexCharacterParameter F
          (𝓕.P S)),
        (∀ j, IsLabel (L j) (c j) False) ∧
        ∀ lam, IsStandardRegularParameter D J.roots R₀ lam →
          ∃ e : Fin m → AdelicGroupPoints F G → ℂ,
            (∀ j, 𝓕.HasPolynomialOrbit S (L j lam + c j) n (e j)) ∧
            𝓕.constantTerm S (φE SQ lam) = ∑ j, e j)

/-- **Meromorphy of the constant terms of the main part and the remainder.** Take the data of
`EisensteinConstantTermPartsStatement` and any functions `Erel SQ S t a` with the properties of
the continued relative Eisenstein series `E^Q_{P_S}(ψ S t a, ·)` listed there. For `Q = P_SQ`
put `M_Q(λ) = ∑_{S ⊆ SQ} ∑_{t reduced for Q} ∑_a coeff S t a λ · Erel SQ S t a (w_t λ)` and
`ℰ_Q(λ) = E(λ)_Q − M_Q(λ)`, for every parameter `λ`.

Then for every standard `R = P_S ⊆ Q` there is a set `D'` of parameters containing every
imaginary point of `DE ∩ DM` such that, for every `g`, the constant terms `M_Q(λ)_R(g)` and
`ℰ_Q(λ)_R(g)` are meromorphic in `λ` (in linear coordinates) with domain of holomorphy `D'`.

This is the meromorphic continuation used in Lapid 2011, p.322 ("By analytic continuation (13)
continues to hold whenever `E_P(·, φ, λ)` and `M(w, λ)φ`, `w ∈ Ω(P; Q)`, are regular"): the
Eisenstein series and the relative Eisenstein series continue as meromorphic functions with
values in a space of functions of uniform moderate growth (Bernstein–Lapid 2024, Theorem 2.3),
on which the constant term along `R` is continuous. -/
def EisensteinPartsConstantTermMeromorphyStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let idx : ArthurTruncation.StandardIndex hG hi ν → StandardIndex F G i ν := fun S =>
    ⟨S.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)⟩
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
      AdelicGroupPoints F G → ℂ)
    (DE : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ l, IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J.roots) (Standard.unipotentToParabolic i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (v l)) →
    (∀ l, IsMeromorphicInCoordinatesOn (b l) Set.univ) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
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
      ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ)
    (DM : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))),
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a,
      IsSquareIntegrableInducedForm K (hK S).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν S.roots) (Standard.unipotentToParabolic i ν S.roots)
      (Standard.leviToParabolic i ν S.roots) (ψ S t a)) →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t a,
      IsMeromorphicInCoordinatesOn (coeff S t a) DM) →
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) t, ∃ R : ℝ,
      ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      ∑ l, b l lam * (hK J).intertwiningOperator (hK S)
          (Standard.unipotentToParabolic i ν J.roots)
          (Standard.leviToParabolic i ν J.roots) (Standard.unipotentToParabolic i ν S.roots)
          (cw S t) (π S) (w S t) (v l) lam g =
        ∑ a, coeff S t a lam * ψ S t a g) →
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let Δ0 := simpleFinset ν hG hi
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
        AdelicGroupPoints F G → ℂ)
    (DR : Finset (characterLattice T) → ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Ω S → Fin k → Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots))),
    (∀ (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S)
        (a : Fin k) (hLJ : idx S ≤ 𝓕.finsetIndex SQ),
      Set.range (imaginaryParameter F (Standard.parabolicScheme i ν S.roots)) ⊆ DR SQ S t a ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun mu => Erel SQ S t a mu g) (DR SQ S t a)) ∧
      (∃ R : ℝ, ∀ mu : ComplexCharacterParameter F (𝓕.P (idx S)),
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
            Erel SQ S t a mu = np.relativeEisensteinSeries ((hK S).parameterTwist (ψ S t a) mu)) ∧
      ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν S.roots),
        𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ)
          (Erel SQ S t a (imaginaryParameter F _ x))) →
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
  ∀ SQ ∈ Δ0.powerset, ∀ S : StandardIndex F G i ν, S ≤ 𝓕.finsetIndex SQ →
    ∃ D' : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)),
      (∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
        imaginaryParameter F _ x ∈ DE ∩ DM → imaginaryParameter F _ x ∈ D') ∧
      ∀ g, IsMeromorphicInCoordinatesOn (fun lam => 𝓕.constantTerm S (φM SQ lam) g) D' ∧
        IsMeromorphicInCoordinatesOn (fun lam => 𝓕.constantTerm S (φE SQ lam) g) D'

/-- **Exponents at a point of holomorphy from a regular expansion.** Let `Φ(λ)` be a family of
functions on `G(𝔸)`, indexed by the parameters `λ ∈ 𝔞_{P,ℂ}^*` of a standard parabolic
`P = P_J`, that is meromorphic in `λ` (in linear coordinates, pointwise in `g`) with domain of
holomorphy `DΦ`. Suppose that on a translated positive chamber (`R₀`-regular `λ`) `Φ(λ)` is a
sum of `m` functions with polynomial orbits of degree at most `n` along the split component of a
standard parabolic `R = P_S`, with unnormalized exponents `L_k λ + c_k` affine in `λ`. Let
`λ₀ ∈ DΦ` be a point at which `Φ(λ₀)` is a finite sum of functions with generalized unnormalized
exponents `κ` along `R` (`HasUnnormalizedExponent`).

Then `Φ(λ₀)` is a sum of functions with polynomial orbits whose exponents are among the values
`L_k λ₀ + c_k`, and whose degrees `d_j` satisfy `∑_j (d_j + 1) ≤ m (n + 1)`.

This is the analytic continuation of (13) in Lapid 2011, p.322. The functions
`∏_k (R(a) − a^{L_k λ + c_k})^{n+1} Φ(λ)`, for `a` in the split component of `R` acting by
left translation, vanish on the regular region and are meromorphic in `λ`, so they vanish at
`λ₀`; for `a` in general position this separates the exponents of `Φ(λ₀)`. -/
def PolynomialOrbitRegularContinuationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  ∀ (D : RelativeRootReflectionData i) (J : ArthurTruncation.StandardIndex hG hi ν)
    (S : StandardIndex F G i ν),
  letI := 𝓕.affineP S
  letI := 𝓕.finiteTypeP S
  ∀ (Φ : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) →
      AdelicGroupPoints F G → ℂ)
    (DΦ : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)))
    (m n : ℕ) (L : Fin m → ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
      →ₗ[ℂ] ComplexCharacterParameter F (𝓕.P S)) (c : Fin m → ComplexCharacterParameter F
      (𝓕.P S)) (R₀ : ℝ) (lam₀ : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)),
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => Φ lam g) DΦ) → lam₀ ∈ DΦ →
    (∀ lam, IsStandardRegularParameter D J.roots R₀ lam →
      ∃ e : Fin m → AdelicGroupPoints F G → ℂ,
        (∀ k, 𝓕.HasPolynomialOrbit S (L k lam + c k) n (e k)) ∧ Φ lam = ∑ k, e k) →
    ∀ (es : Finset (ComplexCharacterParameter F (𝓕.P S)))
      (h : ComplexCharacterParameter F (𝓕.P S) → AdelicGroupPoints F G → ℂ),
      Φ lam₀ = ∑ κ ∈ es, h κ → (∀ κ ∈ es, 𝓕.HasUnnormalizedExponent S κ (h κ)) →
    ∃ (r : ℕ) (nu : Fin r → ComplexCharacterParameter F (𝓕.P S)) (deg : Fin r → ℕ)
      (f : Fin r → AdelicGroupPoints F G → ℂ),
      ∑ j, (deg j + 1) ≤ m * (n + 1) ∧
      (∀ j, 𝓕.HasPolynomialOrbit S (nu j) (deg j) (f j)) ∧
      Φ lam₀ = ∑ j, f j ∧
      ∀ j, ∃ k, nu j = L k lam₀ + c k

/-- **Lapid 2011, Lemma 6 (p.322), read for the real part of a Bruhat label.** Let
`φ ∈ 𝒜²_P` be a square-integrable form on a standard parabolic `P = P_J`, `R = P_S` a standard
parabolic, `s ∈ _RΩ_P` an index of standard Bruhat data `b` for `(P, R)`, and `μ` a normalized
exponent of the constant term of `φ` along the source parabolic `P_s` of the cell (an element of
a decomposition into generalized eigenfunctions with nonzero component). For an imaginary
parameter `λ`, the label of the cell is `ν = [s λ]_R + [s(μ + ρ_{P_s}) − s ρ_{P_s}]_R + ρ_R`
(slope and offset of the cell, formula (13)).

Then the real part of `ν − ρ_R`, restricted to `T` and read as a linear form `a` on `𝔞_0`, does
not depend on `λ`; it is `∑_{α ∈ Δ_0} y_α α` with all `y_α ≤ 0`; it is also the real part of
`X ↦ ⟨ν − ρ_R, (X − X_G)_R⟩` (`truncatedInnerProductExponent` with `ρ_R`); and if `a = 0`, then
`s β` lies in the `ℤ`-span of `Δ_0^R` for every `β ∈ Δ_0^P`, that is, `s M_P s⁻¹ ⊆ M_R`.

Lemma 6 gives the signs on the split component of the target `Q_s` of the cell, and the
projection `[·]_R` keeps them, since the simple roots of `M_R` have nonpositive inner products
with the other simple roots. -/
def BruhatLabelRealPartStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let idx : ArthurTruncation.StandardIndex hG hi ν → StandardIndex F G i ν := fun S =>
    ⟨S.roots, fun _ hα => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hα)⟩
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
  ∀ (J : ArthurTruncation.StandardIndex hG hi ν) (φ : AdelicGroupPoints F G → ℂ),
    IsSquareIntegrableInducedForm K (hK J).isCompact rho hsmooth hcalc
      (Standard.parabolicHom i ν J.roots) (Standard.unipotentToParabolic i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) φ →
  ∀ (S : StandardIndex F G i ν) (b : StandardBruhatConstantTermData 𝓕 (idx J) S) (s : b.Index)
    (es : Finset (ComplexCharacterParameter F (𝓕.P (b.sourceIndex s))))
    (ec : ComplexCharacterParameter F (𝓕.P (b.sourceIndex s)) → AdelicGroupPoints F G → ℂ),
    𝓕.IsAutomorphicExponentDecomposition hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho
      (b.sourceIndex s) (𝓕.constantTerm (b.sourceIndex s) φ) es ec →
  ∀ mu ∈ es, ec mu ≠ 0 →
    letI := 𝓕.affineP S
    letI := 𝓕.finiteTypeP S
    ∃ a : V T →ₗ[ℝ] ℝ,
      (∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧
        a = ∑ α ∈ simpleFinset ν hG hi, y α • eval T α) ∧
      (a = 0 → ∀ β ∈ J.roots, schemeWeylCharacterAction 𝓕.i s.val β ∈
        AddSubgroup.closure S.1) ∧
      ∀ x : RealCharacterParameter F (Standard.parabolicScheme i ν J.roots),
        let nu : ComplexCharacterParameter F (𝓕.P S) :=
          (b.piece s).exponentSlope (b.targetIndex_le s) (b.targetLeviRetraction s)
              (imaginaryParameter F _ x) +
            (b.piece s).exponentOffset (b.targetIndex_le s) (b.targetLeviRetraction s)
              (mu + halfModulusParameter F (𝓕.P (b.sourceIndex s)))
        (∀ X : V T, pair T (restrictToTorus F i ν S.1
            (parameterRealPart F (Standard.parabolicScheme i ν S.1)
              (nu - halfModulusParameter F (𝓕.P S)))) X = a X) ∧
        ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S nu
          (halfModulusParameter F (𝓕.P S)) X).re = a X

/-- **The linear parts of Bruhat labels are contractions.** There is a Hermitian norm on
`𝔞_{0,ℂ}^* = X^*(T) ⊗ ℂ` (the norm of `EuclideanSpace ℂ (Fin m)` transported by a linear
isomorphism `e0`) such that for all standard parabolics `P = P_I` and `R`, all standard Bruhat
data for `(P, R)`, every cell `s` and every parameter `λ ∈ 𝔞_{P,ℂ}^*`, the slope `[s λ]_R` of
the cell satisfies `‖[s λ]_R‖ ≤ ‖λ‖`, both parameters restricted to `T`.

Such a norm comes from a Weyl-invariant inner product on `𝔞_0^*`: the Weyl conjugation of the
cell is an isometry, and `[·]_R` is the orthogonal projection onto `𝔞_R^*` (Lapid 2011,
Corollary 2, p.323: the exponents lie in a ball of radius `‖λ‖ + k`). -/
def BruhatSlopeContractionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  ∃ (m : ℕ) (e0 : ComplexCharacterParameter F T.toGrp ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m)),
    ∀ (I R : StandardIndex F G i ν) (b : StandardBruhatConstantTermData 𝓕 I R) (s : b.Index)
      (lam : ComplexCharacterParameter F (𝓕.P I)),
      ‖e0 (parameterRestrict (torusToParabolic F i ν R.1)
          ((b.piece s).exponentSlope (b.targetIndex_le s) (b.targetLeviRetraction s) lam))‖ ≤
        ‖e0 (parameterRestrict (torusToParabolic F i ν I.1) lam)‖

end Langlands.Global
