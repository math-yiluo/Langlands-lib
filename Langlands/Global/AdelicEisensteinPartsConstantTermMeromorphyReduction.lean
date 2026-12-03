import Langlands.Global.AdelicEisensteinWeakBruhatReduction
import Langlands.Global.AdelicEisensteinConstantTermPartsPremises
import Langlands.Global.AdelicRelativeEisensteinConstantTermMeromorphyStatement
import Langlands.Global.AdelicEisensteinFamilyConstantTermMeromorphy
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.Global.LocalWavePacketMainTermWallReduction
import Langlands.Global.LocalWavePacketStandardRegularity
import Langlands.Global.AdelicStandardEisensteinContinuationInvariance
import Langlands.Global.LocalWavePacketMainTermWeylSets
import Langlands.Global.AdelicLeadingCuspidalInjectivityReduction
import Langlands.Global.AdelicCuspidalProductVanishing
import Langlands.Global.AdelicStandardConstantTerm
import Langlands.Global.AdelicStandardNestedLeviParabolic
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Analysis.Meromorphic.SurjectiveParameterPullback

/-! # Meromorphy of the constant terms of the main part and the remainder

`RelativeEisensteinConstantTermMeromorphyStatement` gives a common holomorphy domain for
the constant terms of the main part and the remainder. The imaginary-domain statement
`EisensteinPartsConstantTermMeromorphyStatement` follows by checking membership there. The
main part `M_Q(λ)` is a finite combination `∑ coeff(λ) • Erel(w λ)` of continued relative
Eisenstein series composed with surjective linear parameter maps. The remainder is
`E(λ)_Q − M_Q(λ)`. By transitivity, the constant term along `R ⊆ Q` of `E(λ)_Q` is that of
`E(λ)`, which is meromorphic by
`EisensteinFamilyConstantTerm.eisensteinFamily_constantTerm`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct Set
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces Langlands.Aubert.General.RationalPointFamily
  StandardParabolicFamily

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (𝓕 : StandardParabolicFamily F G)

/-- Finite linear combinations of functions with integrable constant-term integrands along `Q`
have integrable constant-term integrands along `Q`, and the constant term is linear. -/
theorem constantTerm_finsetSum_smul_of_integrable {κ : Type*} (s : Finset κ)
    {Q : StandardIndex F G 𝓕.i 𝓕.ν} (c : κ → ℂ) {f : κ → AdelicGroupPoints F G → ℂ}
    (hf : ∀ j ∈ s, 𝓕.HasIntegrableConstantTerm Q (f j)) :
    𝓕.HasIntegrableConstantTerm Q (∑ j ∈ s, c j • f j) ∧
      ∀ g, 𝓕.constantTerm Q (∑ j ∈ s, c j • f j) g =
        ∑ j ∈ s, c j * 𝓕.constantTerm Q (f j) g := by
  refine ⟨fun g => ?_, fun g => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact integrable_finsetSum s fun j hj => (hf j hj g).const_mul (c j)
  · have hsum : (fun x => ∑ j ∈ s, c j * f j x) = ∑ j ∈ s, c j • f j := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [hsum] using congrFun (𝓕.constantTerm_finset_sum Q s c f hf) g

/-- Finite sums of functions with integrable constant-term integrands along `Q` have integrable
constant-term integrands along `Q`, and the constant term of the sum is the sum of the constant
terms. -/
theorem constantTerm_finsetSum_of_integrable {κ : Type*} (s : Finset κ)
    {Q : StandardIndex F G 𝓕.i 𝓕.ν} {f : κ → AdelicGroupPoints F G → ℂ}
    (hf : ∀ j ∈ s, 𝓕.HasIntegrableConstantTerm Q (f j)) :
    𝓕.HasIntegrableConstantTerm Q (∑ j ∈ s, f j) ∧
      ∀ g, 𝓕.constantTerm Q (∑ j ∈ s, f j) g = ∑ j ∈ s, 𝓕.constantTerm Q (f j) g := by
  simpa only [one_smul, one_mul] using
    (𝓕.constantTerm_finsetSum_smul_of_integrable s (fun _ => (1 : ℂ)) hf)

end StandardParabolicFamily

open scoped Classical in
/-- The constant terms of the Eisenstein main part and remainder are meromorphic in
coordinates on one holomorphy domain for each standard pair `R ≤ Q`. The domain contains
each parameter of `DE ∩ DM` whose images under the Weyl parameter maps belong to the
relative domains for all indices with inducing parabolic contained in `Q`. Each relative
family is pointwise meromorphic in coordinates and agrees with the absolutely summable
relative series at sufficiently regular intrinsic parameters. -/
def EisensteinPartsConstantTermMeromorphyOnCommonDomainStatement : Prop :=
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
            Erel SQ S t a mu = np.relativeEisensteinSeries ((hK S).parameterTwist (ψ S t a) mu))) →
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
      (∀ lam ∈ DE ∩ DM,
        (∀ (S' : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S') (a : Fin k),
          idx S' ≤ 𝓕.finsetIndex SQ → wpar S' t lam ∈ DR SQ S' t a) → lam ∈ D') ∧
      ∀ g, IsMeromorphicInCoordinatesOn (fun lam => 𝓕.constantTerm S (φM SQ lam) g) D' ∧
        IsMeromorphicInCoordinatesOn (fun lam => 𝓕.constantTerm S (φE SQ lam) g) D'

set_option maxHeartbeats 1600000 in
/-- Relative constant-term meromorphy gives a common holomorphy domain for the two parts. -/
theorem eisensteinPartsConstantTermMeromorphyOnCommonDomain
    (hB : RelativeEisensteinConstantTermMeromorphyStatement) :
    EisensteinPartsConstantTermMeromorphyOnCommonDomainStatement := by
  classical
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 idx K hKmax hK hKlevi D N d rho hsmooth hcalc
    hrho π hπ J q v b E DE hv hb hE hER Ω _ w cw hw hinj hsurj k ψ coeff DM hψ hcoeff hexp
    Δ0 wpar IsReduced Erel DR hErel φM φE SQ hSQ S hS
  have instAff' : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hfinJ : FiniteDimensional ℂ
      (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)) := (hE 1).1
  /- The root presentation of `P_J` and the comparison of regularity conditions. -/
  have hmonoF : ∀ L, Mono (CommGroupScheme.groupHom (𝓕.f L)).hom.hom.left := by
    intro L
    let := (𝓕.isCompatible L).splitComponent.1.isSplitSubtorus.mono
    let := (𝓕.isCompatible L).levi.isClosedSubgroup.mono
    let := (𝓕.isCompatible L).parabolic.isClosedSubgroup.mono
    have : Mono (𝓕.a L ≫ 𝓕.l L ≫ 𝓕.p L).hom.hom.left := by
      change Mono ((𝓕.a L).hom.hom.left ≫ (𝓕.l L).hom.hom.left ≫ (𝓕.p L).hom.hom.left)
      infer_instance
    exact mono_of_mono_fac
      (congrArg (fun z => z.hom.hom.left) (𝓕.isCompatible L).factor_comp)
  let instW : Fintype (relativeWeylGroup 𝓕.i) :=
    @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  have htorus (L : Langlands.Global.StandardIndex F G 𝓕.i 𝓕.ν) :
      restrictToTorus F 𝓕.i 𝓕.ν L.val = 𝓕.torusRestrictReal L := by
    have h : torusToParabolic F 𝓕.i 𝓕.ν L.val = 𝓕.torus L ≫ 𝓕.l L := by
      have : Mono (𝓕.p L) := by
        let : Mono (𝓕.p L).hom.hom.left := (𝓕.isCompatible L).parabolic.isClosedSubgroup.mono
        have hpOver : Mono (𝓕.p L).hom.hom := Over.mono_of_mono_left _
        exact (Grp.forget _).mono_of_mono_map (f := 𝓕.p L) hpOver
      apply (cancel_mono (𝓕.p L)).mp
      exact (torusToParabolic_comp F 𝓕.i 𝓕.ν L.val).trans (by
        rw [Category.assoc]
        exact (𝓕.torus_comp L).symm)
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [h]
    rfl
  let r : ParabolicRootPresentation (Standard.parabolicHom i ν J.roots)
      (Standard.leviToParabolic i ν J.roots) (𝓕.a (idx J)) := 𝓕.rootPresentation (idx J)
  have : Mono r.data.i.hom.hom.left := ‹Mono i.hom.hom.left›
  let _ : Fintype (relativeWeylGroup r.data.i) := instW
  have : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := hmonoF (idx J)
  have hA : IsSplitTorus (𝓕.A (idx J)).toGrp :=
    (𝓕.isCompatible (idx J)).splitComponent.isCentralSplitTorus.1.1
  have hT : IsSplitTorus T.toGrp := hi.1.1
  have hcompare : ∀ R : ℝ, ∃ R' : ℝ, ∀ lam,
      IsStandardRegularParameter D J.roots R' lam → r.IsRegularParameter hA hT R lam := by
    intro R
    obtain ⟨R', hR'⟩ := 𝓕.exists_isRegularParameter_of_coroot_lt D (idx J) hA hT R
    refine ⟨R', fun lam hlam => hR' lam fun α hα hαJ => ?_⟩
    rw [← htorus (idx J)]
    exact hlam α hα hαJ
  /- The Eisenstein family: continuity, invariance and constant-term meromorphy on `DE`. -/
  have hJs : J.roots ⊆ simpleRelativeRoots i ν := (idx J).2
  have hstrJ := Standard.parabolicStructure i ν hG hi hν J.roots hJs
  let : IsClosedImmersion (Standard.parabolicHom i ν J.roots).hom.hom.left :=
    (𝓕.isCompatible (idx J)).parabolic.isClosedSubgroup
  let : IsAffine (Standard.parabolicScheme i ν J.roots).X.left :=
    isAffine_of_isAffineHom (Standard.parabolicHom i ν J.roots).hom.hom.left
  obtain ⟨R₀, hR₀⟩ := hER
  have hPatch : ∀ (m : ℕ)
      (e : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots))
      (R : ℝ), ∃ V : Set (Fin m → ℂ), IsOpen V ∧ V.Nonempty ∧
        ∀ t ∈ V, r.IsRegularParameter hA hT R (e t) ∧
          ∀ g, E (e t) g = ∑ l, b l (e t) * (hK J).eisensteinSeries (v l) (e t) g := by
    intro m e R
    obtain ⟨R', hR'⟩ := hcompare R
    refine ⟨{t | IsStandardRegularParameter D J.roots (max R' R₀) (e t)},
      isOpen_setOf_isStandardRegularParameter hi D _ e, ?_, fun t ht =>
        ⟨hR' _ fun α hα hαJ => (le_max_left R' R₀).trans_lt (ht α hα hαJ),
          hR₀ _ fun α hα hαJ => (le_max_right R' R₀).trans_lt (ht α hα hαJ)⟩⟩
    obtain ⟨lam, hlam⟩ := exists_isStandardRegularParameter hG hi hν D hJs (max R' R₀)
    exact ⟨e.symm lam, by simpa using hlam⟩
  obtain ⟨hEcont, hEinv, hEct⟩ := EisensteinFamilyConstantTerm.eisensteinFamily_constantTerm r hA
    hT hG hstrJ.2.2.1 (hK J) rho hsmooth hcalc hKmax hrho (fun l => (hv l).1) hb hE hPatch
  /- The relative Eisenstein series: continuity, invariance and constant-term meromorphy. -/
  have hKmin : IsIwasawaCompact (𝓕.p (𝓕.indexOfSimpleRoots ∅)) K := by
    have h0 : 𝓕.indexOfSimpleRoots ∅ = idx ⟨∅, Finset.empty_mem_powerset _⟩ :=
      Subtype.ext ((rootSet_empty 𝓕.i 𝓕.ν).trans Finset.coe_empty.symm)
    rw [h0]
    exact hK _
  let J' := 𝓕.finsetIndex SQ
  have hle : ∀ S' : ArthurTruncation.StandardIndex hG hi ν, S'.1 ⊆ SQ → idx S' ≤ J' := by
    intro S' hsub
    show (idx S').1 ⊆ J'.1
    intro α hα
    exact ⟨hsub hα, (idx S').2 hα⟩
  have hBapp : ∀ (S' : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S') (a : Fin k),
      S'.1 ⊆ SQ →
      (∀ mu ∈ DR SQ S' t a, Continuous (Erel SQ S' t a mu) ∧
        IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (𝓕.p J') (𝓕.iU J') (𝓕.l J'))
          (Erel SQ S' t a mu)) ∧
      ∀ g, IsMeromorphicInCoordinatesOn (fun mu => 𝓕.constantTerm S (Erel SQ S' t a mu) g)
        (DR SQ S' t a) := by
    intro S' t a hsub
    have hLJ := hle S' hsub
    obtain ⟨hmer, R, hR⟩ := hErel SQ S' t a hLJ
    let np := (standardNestedLeviParabolic 𝓕 (idx S') J' hLJ).some
    have h := hB F G 𝓕 (idx S') J' hLJ np K (hK S') hKmin hKmax hKlevi rho hsmooth hrho
      (ψ S' t a) (hψ S' t a) (Erel SQ S' t a) (DR SQ S' t a) hmer
      ⟨R, fun mu hmu => hR mu hmu np⟩
    exact ⟨h.1, h.2 S hS⟩
  /- The parameter maps are surjective, so meromorphy pulls back along them. -/
  have hwsurj : ∀ (S' : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S'),
      Function.Surjective (wpar S' t) := by
    intro S' t mu
    have hlJ : IsRationalLeviSubgroup (Standard.leviToParabolic i ν J.roots) := hstrJ.2.1
    have hlS : IsRationalLeviSubgroup (Standard.leviToParabolic i ν S'.roots) :=
      (Standard.parabolicStructure i ν hG hi hν S'.roots (idx S').2).2.1
    obtain ⟨c', -, -, h2⟩ := (hw S' t).exists_weylParameter_inverse hlJ hlS (hπ J) (hπ S')
    exact ⟨weylParameter (Standard.leviToParabolic i ν S'.roots) c' (π J) mu,
      LinearMap.congr_fun h2 mu⟩
  have hpull : ∀ (S' : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S') (a : Fin k),
      S'.1 ⊆ SQ → ∀ g, IsMeromorphicInCoordinatesOn
        (fun lam => 𝓕.constantTerm S (Erel SQ S' t a (wpar S' t lam)) g)
        (wpar S' t ⁻¹' DR SQ S' t a) := fun S' t a hsub g =>
    surjectiveMeromorphicParameterPullback _ _ (wpar S' t) (hwsurj S' t) _ _
      ((hBapp S' t a hsub).2 g)
  /- The common domain. -/
  let D' : Set (ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)) :=
    DE ∩ ⋂ x : (Σ S' : ArthurTruncation.StandardIndex hG hi ν, Ω S' × Fin k),
      {lam | x.1.1 ⊆ SQ → lam ∈ DM ∧ wpar x.1 x.2.1 lam ∈ DR SQ x.1 x.2.1 x.2.2}
  have hD' : IsOpenDenseInCoordinates D' := by
    refine (hE 1).isOpenDenseInCoordinates.inter
      (isOpenDenseInCoordinates_iInter_of_finite fun x => ?_)
    by_cases hx : x.1.1 ⊆ SQ
    · have heq : {lam | x.1.1 ⊆ SQ → lam ∈ DM ∧ wpar x.1 x.2.1 lam ∈ DR SQ x.1 x.2.1 x.2.2} =
          DM ∩ wpar x.1 x.2.1 ⁻¹' DR SQ x.1 x.2.1 x.2.2 := by
        ext lam
        simp [hx]
      rw [heq]
      exact (hcoeff x.1 x.2.1 x.2.2).isOpenDenseInCoordinates.inter
        (hpull x.1 x.2.1 x.2.2 hx 1).isOpenDenseInCoordinates
    · have heq : {lam | x.1.1 ⊆ SQ → lam ∈ DM ∧ wpar x.1 x.2.1 lam ∈ DR SQ x.1 x.2.1 x.2.2} =
          univ := by
        ext lam
        simp [hx]
      rw [heq]
      exact isOpenDenseInCoordinates_univ
  have hmemD' : ∀ lam ∈ D', ∀ (S' : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S')
      (a : Fin k), S'.1 ⊆ SQ → lam ∈ DM ∧ wpar S' t lam ∈ DR SQ S' t a :=
    fun lam hlam S' t a hsub => mem_iInter.mp hlam.2 ⟨S', t, a⟩ hsub
  /- Integrability of the relative summands on `D'`. -/
  have hgood : ∀ lam ∈ D', ∀ (S' : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S')
      (a : Fin k), S'.1 ⊆ SQ →
      𝓕.HasIntegrableConstantTerm S (Erel SQ S' t a (wpar S' t lam)) := by
    intro lam hlam S' t a hsub g
    have h := (hBapp S' t a hsub).1 _ (hmemD' lam hlam S' t a hsub).2
    exact 𝓕.integrable_constantTermIntegrand_of_le J' S hS h.1 h.2 g
  /- The constant term of `E(λ)` along `S`. -/
  have hU := 𝓕.isUnipotentRadical S
  let : IsClosedImmersion (𝓕.iU S).hom.hom.left := hU.1.isClosedSubgroup
  let : IsClosedImmersion (𝓕.p S).hom.hom.left := (𝓕.isCompatible S).parabolic.isClosedSubgroup
  let : IsAffine (𝓕.P S).X.left := isAffine_of_isAffineHom (𝓕.p S).hom.hom.left
  let : IsAffine (𝓕.U S).X.left := isAffine_of_isAffineHom (𝓕.iU S).hom.hom.left
  let : IsClosedImmersion (𝓕.iU S ≫ 𝓕.p S).hom.hom.left := 𝓕.closedU S
  have hctE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => 𝓕.constantTerm S (E lam) g) DE :=
    fun g => hEct (𝓕.iU S ≫ 𝓕.p S) hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent g
  /- The two constant terms, for any finite sets of Weyl representatives with `S' ⊆ SQ`. -/
  have key : ∀ (s : ∀ S' : ArthurTruncation.StandardIndex hG hi ν, Finset (Ω S')),
      (∀ (S' : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S'), t ∈ s S' → S'.1 ⊆ SQ) →
      ∀ g, IsMeromorphicInCoordinatesOn (fun lam => 𝓕.constantTerm S
          (∑ S' : ArthurTruncation.StandardIndex hG hi ν, ∑ t ∈ s S', ∑ a,
            coeff S' t a lam • Erel SQ S' t a (wpar S' t lam)) g) D' ∧
        IsMeromorphicInCoordinatesOn (fun lam => 𝓕.constantTerm S
          (𝓕.constantTerm (𝓕.finsetIndex SQ) (E lam) -
            ∑ S' : ArthurTruncation.StandardIndex hG hi ν, ∑ t ∈ s S', ∑ a,
              coeff S' t a lam • Erel SQ S' t a (wpar S' t lam)) g) D' := by
    intro s hs g
    let F1 : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → ℂ := fun lam =>
      ∑ S' : ArthurTruncation.StandardIndex hG hi ν, ∑ t ∈ s S', ∑ a,
        coeff S' t a lam * 𝓕.constantTerm S (Erel SQ S' t a (wpar S' t lam)) g
    have hF1 : IsMeromorphicInCoordinatesOn F1 D' := by
      refine UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum _ hD' fun S' _ => ?_
      refine UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum _ hD' fun t ht => ?_
      refine UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum _ hD' fun a _ => ?_
      exact ((hcoeff S' t a).mul (hpull S' t a (hs S' t ht) g)).congr_mono hD'
        (fun lam hlam => hmemD' lam hlam S' t a (hs S' t ht)) fun _ _ => rfl
    have hsplit : ∀ lam ∈ D', 𝓕.HasIntegrableConstantTerm S
          (∑ S' : ArthurTruncation.StandardIndex hG hi ν, ∑ t ∈ s S', ∑ a,
            coeff S' t a lam • Erel SQ S' t a (wpar S' t lam)) ∧
        𝓕.constantTerm S (∑ S' : ArthurTruncation.StandardIndex hG hi ν, ∑ t ∈ s S', ∑ a,
            coeff S' t a lam • Erel SQ S' t a (wpar S' t lam)) g = F1 lam := by
      intro lam hlam
      have h3 := fun (S' : ArthurTruncation.StandardIndex hG hi ν) (t : Ω S') (ht : t ∈ s S') =>
        𝓕.constantTerm_finsetSum_smul_of_integrable Finset.univ (Q := S)
          (fun a => coeff S' t a lam) (f := fun a => Erel SQ S' t a (wpar S' t lam))
          fun a _ => hgood lam hlam S' t a (hs S' t ht)
      have h2 := fun (S' : ArthurTruncation.StandardIndex hG hi ν) =>
        𝓕.constantTerm_finsetSum_of_integrable (s S') (Q := S)
          (f := fun t => ∑ a, coeff S' t a lam • Erel SQ S' t a (wpar S' t lam))
          fun t ht => (h3 S' t ht).1
      have h1 := 𝓕.constantTerm_finsetSum_of_integrable Finset.univ (Q := S)
        (f := fun S' => ∑ t ∈ s S', ∑ a, coeff S' t a lam • Erel SQ S' t a (wpar S' t lam))
        fun S' _ => (h2 S').1
      refine ⟨h1.1, ?_⟩
      rw [h1.2 g]
      refine Finset.sum_congr rfl fun S' _ => ?_
      rw [(h2 S').2 g]
      exact Finset.sum_congr rfl fun t ht => (h3 S' t ht).2 g
    refine ⟨hF1.congr_mono hD' subset_rfl fun lam hlam => (hsplit lam hlam).2, ?_⟩
    refine (StandardParabolicFamily.isMeromorphicInCoordinatesOn_sub
      ((hctE g).congr_mono hD' inter_subset_left fun _ _ => rfl) hF1).congr_mono hD' subset_rfl
      fun lam hlam => ?_
    have hDE : lam ∈ DE := hlam.1
    let fC : ContinuousRationalFunctions F G :=
      ⟨⟨E lam, fun a x => hEinv lam hDE _ ⟨a, rfl⟩ x⟩, hEcont lam hDE⟩
    have hct1 : 𝓕.HasIntegrableConstantTerm S (𝓕.constantTerm J' (E lam)) :=
      𝓕.hasIntegrableConstantTerm_constantTerm_of_le hS fC
    have htrans : 𝓕.constantTerm S (𝓕.constantTerm J' (E lam)) = 𝓕.constantTerm S (E lam) :=
      𝓕.constantTerm_constantTerm_of_le hS fC
    change 𝓕.constantTerm S (𝓕.constantTerm J' (E lam) - _) g = _
    rw [𝓕.constantTerm_sub_of_integrable hct1 (hsplit lam hlam).1, Pi.sub_apply, htrans,
      (hsplit lam hlam).2]
  refine ⟨D', ?_, ?_⟩
  · intro lam hlam hrelative
    exact ⟨hlam.1, mem_iInter.mpr fun y hy =>
      ⟨hlam.2, hrelative y.1 y.2.1 y.2.2 (hle y.1 hy)⟩⟩
  · exact key _ fun S' t ht => (Finset.mem_filter.mp ht).2.1

/-- **Reduction of the meromorphy of the constant terms of the main part and the remainder.**
The meromorphy of the constant terms of continued relative Eisenstein series
(`RelativeEisensteinConstantTermMeromorphyStatement`) implies
`EisensteinPartsConstantTermMeromorphyStatement`. -/
def EisensteinPartsConstantTermMeromorphyReductionStatement : Prop :=
  RelativeEisensteinConstantTermMeromorphyStatement →
    EisensteinPartsConstantTermMeromorphyStatement

set_option maxHeartbeats 1600000 in
/-- The relative-domain hypotheses place the required imaginary points in the common domain. -/
theorem eisensteinPartsConstantTermMeromorphyReduction :
    EisensteinPartsConstantTermMeromorphyReductionStatement := by
  classical
  intro hB F _ _ G _ _ T i _ ν hG hi hν 𝓕 idx K hKmax hK hKlevi D N d rho hsmooth hcalc
    hrho π hπ J q v b E DE hv hb hE hER Ω _ w cw hw hinj hsurj k ψ coeff DM hψ hcoeff hexp
    Kinf Δ0 wpar IsReduced Erel DR hErel φM φE SQ hSQ S hS
  obtain ⟨D', hcontains, hct⟩ :=
    eisensteinPartsConstantTermMeromorphyOnCommonDomain hB F G T i ν hG hi hν K hKmax hK
      hKlevi D rho hsmooth hcalc hrho π hπ J q v b E DE hv hb hE hER Ω w cw hw hinj hsurj
      k ψ coeff DM hψ hcoeff hexp Erel DR
      (fun SQ S' t a hLJ => by
        obtain ⟨-, hmer, hreg, -⟩ := hErel SQ S' t a hLJ
        exact ⟨hmer, hreg⟩) SQ hSQ S hS
  refine ⟨D', fun x hx => hcontains _ hx ?_, hct⟩
  intro S' t a hLJ
  exact (hErel SQ S' t a hLJ).1
    ⟨realWeylParameter (Standard.leviToParabolic i ν J.roots) (cw S' t) (π S') x,
      (weylParameter_imaginaryParameter _ _ _ x).symm⟩

end Langlands.Global
