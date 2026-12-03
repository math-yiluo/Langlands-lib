import Langlands.Global.AdelicEisensteinConstantTermPartsStatement

/-! # Splitting of Eisenstein constant terms on a dense imaginary domain -/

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

/-- The generic imaginary-domain form of `EisensteinConstantTermPartsStatement`.
The relative continuations have domains with open dense imaginary traces. Their transported
imaginary domains contain a common open dense set of source parameters. On that set, at
parameters in `DE ∩ DM`, the two automorphic parts of the constant term have the uniform
exponent bounds of Lapid (2011), (12), (13) and Corollary 2. -/
def EisensteinGenericConstantTermPartsStatement : Prop :=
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
  ∃ (kb : ℕ) (AM AE : Finset (V T →ₗ[ℝ] ℝ)),
    (∀ a ∈ AM ∪ AE, ∃ y : characterLattice T → ℝ, (∀ α, y α ≤ 0) ∧
      a = ∑ α ∈ Δ0, y α • eval T α) ∧
    0 ∉ AE ∧
  ∃ (m : ℕ) (e0 : ComplexCharacterParameter F T.toGrp ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m))
    (bruhat : ∀ R : StandardIndex F G i ν, StandardBruhatConstantTermData 𝓕 (idx J) R)
    (Erel : Finset (characterLattice T) → ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Ω S → Fin k → ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots) →
        AdelicGroupPoints F G → ℂ)
    (DR : Finset (characterLattice T) → ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Ω S → Fin k → Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν S.roots))),
    (∀ (SQ : Finset (characterLattice T)) (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S)
        (a : Fin k) (hLJ : idx S ≤ 𝓕.finsetIndex SQ),
      (∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ]
          RealCharacterParameter F (Standard.parabolicScheme i ν S.roots)),
        IsOpen ((imaginaryParameter F _ ∘ e) ⁻¹' DR SQ S t a) ∧
          Dense ((imaginaryParameter F _ ∘ e) ⁻¹' DR SQ S t a)) ∧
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
        imaginaryParameter F _ x ∈ DR SQ S t a →
        𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ)
          (Erel SQ S t a (imaginaryParameter F _ x))) ∧
    (∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (a : Fin k)
        (x : RealCharacterParameter F (Standard.parabolicScheme i ν S.roots)),
      imaginaryParameter F _ x ∈ DR S.1 S t a →
      Erel S.1 S t a (imaginaryParameter F _ x) =
        (hK S).parameterTwist (ψ S t a) (imaginaryParameter F _ x)) ∧
    ∃ good : Set (RealCharacterParameter F (Standard.parabolicScheme i ν J.roots)),
      (∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ]
          RealCharacterParameter F (Standard.parabolicScheme i ν J.roots)),
        IsOpen (e ⁻¹' good) ∧ Dense (e ⁻¹' good)) ∧
      (∀ x ∈ good, ∀ SQ ∈ Δ0.powerset,
        ∀ (S : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S) (a : Fin k),
          idx S ≤ 𝓕.finsetIndex SQ → wpar S t (imaginaryParameter F _ x) ∈ DR SQ S t a) ∧
    ∀ x ∈ good, imaginaryParameter F _ x ∈ DE ∩ DM →
      let lam := imaginaryParameter F _ x
      𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top (E lam) ∧
      ∀ SQ ∈ Δ0.powerset,
        let φM : AdelicGroupPoints F G → ℂ :=
          ∑ S : ArthurTruncation.StandardIndex hG hi ν,
            ∑ t ∈ Finset.univ.filter (fun t : Ω S => S.1 ⊆ SQ ∧ IsReduced SQ S t),
              ∑ a, coeff S t a lam • Erel SQ S t a (wpar S t lam)
        let φE : AdelicGroupPoints F G → ℂ := 𝓕.constantTerm (𝓕.finsetIndex SQ) (E lam) - φM
        𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) φM ∧
        𝓕.IsAutomorphicOn hsmooth Kinf rho (𝓕.finsetIndex SQ) φE ∧
        ∀ S : StandardIndex F G i ν, S ≤ 𝓕.finsetIndex SQ →
          letI := 𝓕.affineP S
          letI := 𝓕.finiteTypeP S
          (∃ (n : ℕ) (nu : Fin n → ComplexCharacterParameter F (𝓕.P S)) (deg : Fin n → ℕ)
              (f : Fin n → AdelicGroupPoints F G → ℂ),
            ∑ j, (deg j + 1) ≤ kb ∧
            (∀ j, 𝓕.HasPolynomialOrbit S (nu j) (deg j) (f j)) ∧
            𝓕.constantTerm S φM = ∑ j, f j ∧
            ∀ j, (∃ a ∈ AM, (∀ X : V T, pair T (restrictToTorus F i ν S.1
                  (parameterRealPart F (Standard.parabolicScheme i ν S.1)
                    (nu j - halfModulusParameter F (𝓕.P S)))) X = a X) ∧
                ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S (nu j)
                  (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
              ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
                  (nu j - halfModulusParameter F (𝓕.P S)))‖ ≤
                ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots) lam)‖ + kb) ∧
          (∃ (n : ℕ) (nu : Fin n → ComplexCharacterParameter F (𝓕.P S)) (deg : Fin n → ℕ)
              (f : Fin n → AdelicGroupPoints F G → ℂ),
            ∑ j, (deg j + 1) ≤ kb ∧
            (∀ j, 𝓕.HasPolynomialOrbit S (nu j) (deg j) (f j)) ∧
            𝓕.constantTerm S φE = ∑ j, f j ∧
            ∀ j, (∃ a ∈ AE, (∀ X : V T, pair T (restrictToTorus F i ν S.1
                  (parameterRealPart F (Standard.parabolicScheme i ν S.1)
                    (nu j - halfModulusParameter F (𝓕.P S)))) X = a X) ∧
                ∀ X : V T, (truncatedInnerProductExponent F i ν hG hi hν D S (nu j)
                  (halfModulusParameter F (𝓕.P S)) X).re = a X) ∧
              ‖e0 (parameterRestrict (torusToParabolic F i ν S.1)
                  (nu j - halfModulusParameter F (𝓕.P S)))‖ ≤
                ‖e0 (parameterRestrict (torusToParabolic F i ν J.roots) lam)‖ + kb ∧
              ∃ (s : (bruhat S).Index) (l : Fin q)
                (es : Finset (ComplexCharacterParameter F (𝓕.P ((bruhat S).sourceIndex s))))
                (ec : ComplexCharacterParameter F (𝓕.P ((bruhat S).sourceIndex s)) →
                  AdelicGroupPoints F G → ℂ),
                (∃ β ∈ J.roots, schemeWeylCharacterAction 𝓕.i s.val β ∉
                  AddSubgroup.closure (SQ : Set (characterLattice T))) ∧
                𝓕.IsAutomorphicExponentDecomposition hsmooth Kinf rho ((bruhat S).sourceIndex s)
                  (𝓕.constantTerm ((bruhat S).sourceIndex s) (v l)) es ec ∧
                ∃ mu ∈ es, ec mu ≠ 0 ∧
                  nu j = ((bruhat S).piece s).exponentSlope ((bruhat S).targetIndex_le s)
                      ((bruhat S).targetLeviRetraction s) lam +
                    ((bruhat S).piece s).exponentOffset ((bruhat S).targetIndex_le s)
                      ((bruhat S).targetLeviRetraction s)
                      (mu + halfModulusParameter F (𝓕.P ((bruhat S).sourceIndex s))))

end Langlands.Global
