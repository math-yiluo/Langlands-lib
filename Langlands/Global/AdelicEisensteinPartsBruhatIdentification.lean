import Langlands.Global.AdelicEisensteinPartsBruhatIdentificationStatement
import Langlands.Global.AdelicFullSourceBruhatCellIdentity
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.Global.IntertwiningDifference.EisensteinContinuity
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.AdelicStandardEisensteinContinuationInvariance
import Langlands.Global.ArthurParabolicSpacesProof

/-! # The main part and the remainder as sums of Bruhat summands at regular parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

namespace StandardParabolicFamily.StandardBruhatConstantTermData

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I Q : StandardIndex F G fam.i fam.ν}
  (b : StandardBruhatConstantTermData fam I Q)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "Fun" => (AdelicGroupPoints F G → ℂ)

attribute [local instance] isClosedImmersion_p

set_option maxHeartbeats 1600000 in
/-- **The constant term of a finite combination of Eisenstein series.** For automorphic forms
`v_l` on `U_I(𝔸) M_I(F) \ G(𝔸)` and scalars `b_l(λ)`, there is `R` such that the constant term
along `Q` of `∑_l b_l(λ) E(v_l, λ)` is `∑_w ∑_l b_l(λ) · b.summand hKmin w (v l) λ` whenever
`R < ⟨Re λ|_T, α^∨⟩` for every simple root `α ∉ I`. The sum runs over all Bruhat cells of `b`.
In each cell `w`, the intertwining integral takes the source constant term `(v_l)_{P_w}` and
the restriction of `λ` to `P_w` (Lapid 2011, §6, Proposition 4). -/
theorem exists_threshold_constantTerm_eisenstein_sum [Fintype (relativeWeylGroup fam.i)]
    [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
    (D : RelativeRootReflectionData fam.i) (hKI : IsIwasawaCompact (fam.p I) K)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hKmax : IsMaximalCompactSubgroup F G K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)
    {q : ℕ} (v : Fin q → Fun)
    (hv : ∀ l, fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I (v l))
    (bl : Fin q → ComplexCharacterParameter F (fam.P I) → ℂ) :
    ∃ R : ℝ, ∀ lam : ComplexCharacterParameter F (fam.P I),
      (∀ α ∈ simpleRelativeRoots fam.i fam.ν, α ∉ I.val →
        R < RealTorusSpace.pair fam.T (fam.torusRestrictReal I (parameterRealPart F _ lam))
          (ArthurTruncation.corootVector D α)) →
      fam.constantTerm Q (fun g => ∑ l, bl l lam * hKI.eisensteinSeries (v l) lam g) =
        ∑ x : b.Index, ∑ l, bl l lam • b.summand hKmin x (v l) lam := by
  let hA : IsSplitTorus (fam.A I).toGrp := (fam.isCompatible I).splitComponent.1.isSplitSubtorus.1
  let hT : IsSplitTorus fam.T.toGrp := fam.maximalSplit.isSplitSubtorus.1
  have hb (l : Fin q) := standardBruhatConstantTerm b hKI hKmin (fam.rootPresentation I) hA hT
    rho hsmooth hKmax hrho (v l) (hv l)
  choose Rb hRb using hb
  have hc (l : Fin q) := exists_continuous_eisensteinSeries (fam.rootPresentation I) hA hT
    fam.connectedReductive (fam.isUnipotentRadical I) hKI rho hsmooth
    (adelicDifferentialCommutator_of_smooth F G hsmooth) hKmax hrho (hv l)
  choose Rc hRc using hc
  have hb' (l : Fin q) := fam.exists_isRegularParameter_of_coroot_lt D I hA hT (max (Rb l) (Rc l))
  choose Rb' hRb' using hb'
  obtain ⟨M, hM⟩ := exists_threshold_ge Rb'
  refine ⟨M, fun lam hlam => ?_⟩
  have hreg (l : Fin q) : (fam.rootPresentation I).IsRegularParameter hA hT
      (max (Rb l) (Rc l)) lam :=
    hRb' l lam fun α hα hαI => lt_of_le_of_lt (hM l) (hlam α hα hαI)
  have hregb (l : Fin q) : (fam.rootPresentation I).IsRegularParameter hA hT (Rb l) lam :=
    fun α hα => lt_of_le_of_lt (le_max_left _ _) (hreg l α hα)
  have hregc (l : Fin q) : (fam.rootPresentation I).IsRegularParameter hA hT (Rc l) lam :=
    fun α hα => lt_of_le_of_lt (le_max_right _ _) (hreg l α hα)
  have hlin := fam.constantTerm_finset_sum Q Finset.univ (fun l => bl l lam)
    (fun l => hKI.eisensteinSeries (v l) lam) fun l _ g =>
      fam.integrable_constantTermIntegrand_of_rationalInvariant Q (hRc l lam (hregc l))
        (eisensteinSeries_leftRationalInvariant hKI (hv l).1 (fam.isUnipotentRadical I)
          (fam.isCompatible I).levi lam) g
  have hct (l : Fin q) := (hRb l lam (hregb l)).2.2
  rw [hlin]
  funext g
  simp only [hct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

end StandardParabolicFamily.StandardBruhatConstantTermData

open ArthurTruncation ArthurParabolicSpaces StandardParabolicFamily

attribute [local instance] relativeImaginaryIsAffineHomLevi relativeImaginaryMonoSplit
  relativeImaginaryFintypeWeyl relativeImaginaryMonoRoot StandardParabolicFamily.isClosedImmersion_p

set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Main part and remainder as sums of Bruhat summands at regular parameters** (Lapid 2011,
§6: Proposition 4 and (12)). -/
theorem eisensteinPartsBruhatIdentification : EisensteinPartsBruhatIdentificationStatement := by
  classical
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 idx _ K hKmax hK hKlevi D N d rho hsmooth hcalc hrho
    π hπ J q v b E hv hE Ω _ w cw hw hinj hexh k ψ coeff hcoeff wpar IsReduced Erel hErel φM φE
    hKmin SQ hSQ bQ
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Mono 𝓕.i.hom.hom.left := 𝓕.maximalSplit.isSplitSubtorus.mono
  let : ∀ L : Langlands.Global.StandardIndex F G 𝓕.i 𝓕.ν,
      Mono (CommGroupScheme.groupHom (𝓕.f L)).hom.hom.left :=
    fun L => (𝓕.rootPresentation L).mono_groupHom_f
  have hJs (S : ArthurTruncation.StandardIndex hG hi ν) : S.roots ⊆ simpleRelativeRoots i ν :=
    fun β hβ => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp S.2 hβ)
  have hidx : Function.Bijective idx := by
    refine ⟨fun S S' h => ?_, fun L => ?_⟩
    · apply Subtype.ext
      have h' : S.roots = S'.roots := congrArg Subtype.val h
      exact Finset.coe_injective h'
    · refine ⟨⟨(simpleFinset ν hG hi).filter (· ∈ L.val),
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, Subtype.ext ?_⟩
      show ((((simpleFinset ν hG hi).filter (· ∈ L.val) : Finset _)) :
        Set (characterLattice T)) = L.val
      ext α
      rw [Finset.coe_filter, Set.mem_ofPred_eq, mem_simpleFinset hG hi]
      exact ⟨fun h => h.2, fun h => ⟨L.property h, h⟩⟩
  have hK' : ∀ L : Langlands.Global.StandardIndex F G 𝓕.i 𝓕.ν, IsIwasawaCompact (𝓕.p L) K :=
    fun L => by
      obtain ⟨S, rfl⟩ := hidx.2 L
      exact hK S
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
  have htS (S : ArthurTruncation.StandardIndex hG hi ν)
      (y : RealCharacterParameter F (Standard.parabolicScheme i ν S.roots)) :
      restrictToTorus F i ν S.roots y = 𝓕.torusRestrictReal (idx S) y :=
    LinearMap.congr_fun (htorus (idx S)) y
  have hreg_to (R : ℝ) (lam : ComplexCharacterParameter F (𝓕.P (idx J)))
      (h : IsStandardRegularParameter D J.roots R lam) :
      ∀ α ∈ simpleRelativeRoots 𝓕.i 𝓕.ν, α ∉ (idx J).val →
        R < RealTorusSpace.pair 𝓕.T (𝓕.torusRestrictReal (idx J) (parameterRealPart F _ lam))
          (ArthurTruncation.corootVector (i := i) D α) := by
    intro α hα hαJ
    have h' := h α hα hαJ
    rw [htS J] at h'
    exact h'
  have hreg_of (R : ℝ) (lam : ComplexCharacterParameter F (𝓕.P (idx J)))
      (h : ∀ α ∈ simpleRelativeRoots 𝓕.i 𝓕.ν, α ∉ (idx J).val →
        R < RealTorusSpace.pair 𝓕.T (𝓕.torusRestrictReal (idx J) (parameterRealPart F _ lam))
          (ArthurTruncation.corootVector (i := i) D α)) :
      IsStandardRegularParameter D J.roots R lam := by
    intro α hα hαJ
    rw [htS J]
    exact h α hα hαJ
  have hSQs : ∀ α ∈ SQ, α ∈ simpleRelativeRoots i ν := fun α h =>
    (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp hSQ h)
  have hQval : ∀ α, α ∈ (𝓕.finsetIndex SQ).val ↔ α ∈ SQ := fun α => by
    show α ∈ (↑SQ ∩ simpleRelativeRoots 𝓕.i 𝓕.ν : Set (characterLattice T)) ↔ α ∈ SQ
    exact ⟨fun h => h.1, fun h => ⟨h, hSQs α h⟩⟩
  obtain ⟨lam₀, hlam₀⟩ := exists_isStandardRegularParameter hG hi hν D (hJs J) 0
  let Reg : ComplexCharacterParameter F (𝓕.P (idx J)) → Prop :=
    fun lam => IsStandardRegularParameter D J.roots 0 lam
  have hReg : ∀ lam, Reg lam → ∀ α ∈ simpleRelativeRoots 𝓕.i 𝓕.ν, α ∉ (idx J).val →
      0 < RealTorusSpace.pair 𝓕.T (𝓕.torusRestrictReal (idx J) (parameterRealPart F _ lam))
        (ArthurTruncation.corootVector (i := i) D α) := fun lam h => hreg_to 0 lam h
  have htrip : ∀ p : (Σ S : ArthurTruncation.StandardIndex hG hi ν, Ω S) × bQ.Index, ∃ R : ℝ,
      bQ.sourceIndex p.2 = idx J → bQ.targetIndex p.2 = idx p.1.1 →
      (∀ lam, 𝓕.chamberEmbedding (idx p.1.1) (parameterRealPart F (𝓕.P (idx p.1.1))
          (weylParameter (𝓕.l (idx J)) (cw p.1.1 p.1.2) (π p.1.1) lam)) =
        relativeWeylRealCharacterAction 𝓕.i p.2.val
          (𝓕.chamberEmbedding (idx J) (parameterRealPart F (𝓕.P (idx J)) lam))) →
      ∀ lam : ComplexCharacterParameter F (𝓕.P (idx J)),
        (∀ α ∈ simpleRelativeRoots 𝓕.i 𝓕.ν, α ∉ (idx J).val →
          R < RealTorusSpace.pair 𝓕.T (𝓕.torusRestrictReal (idx J) (parameterRealPart F _ lam))
            (ArthurTruncation.corootVector (i := i) D α)) →
        ∑ a, coeff p.1.1 p.1.2 a lam • Erel SQ p.1.1 p.1.2 a (wpar p.1.1 p.1.2 lam) =
          ∑ l, b l lam • bQ.summand hKmin p.2 (v l) lam := by
    rintro ⟨⟨S, t⟩, x⟩
    by_cases hm : bQ.sourceIndex x = idx J ∧ bQ.targetIndex x = idx S ∧
      ∀ lam, 𝓕.chamberEmbedding (idx S) (parameterRealPart F (𝓕.P (idx S))
          (weylParameter (𝓕.l (idx J)) (cw S t) (π S) lam)) =
        relativeWeylRealCharacterAction 𝓕.i x.val
          (𝓕.chamberEmbedding (idx J) (parameterRealPart F (𝓕.P (idx J)) lam))
    · obtain ⟨hs, ht, hc⟩ := hm
      have hLQ : idx S ≤ 𝓕.finsetIndex SQ := by
        rw [← ht]
        exact bQ.targetIndex_le x
      obtain ⟨Rc, hRc⟩ := hcoeff S t
      obtain ⟨R, hR⟩ := bQ.exists_threshold_fullSourceSummand_eq hK' D hKmax rho hsmooth hrho x
        hs ht hLQ v (fun l => (hv l).1) b (w S t) (cw S t) (π S) (hπ S) (hw S t) hc (ψ S t)
        (coeff S t) ⟨Rc, fun lam hlam g => hRc lam (hreg_of Rc lam hlam) g⟩ (Erel SQ S t)
        (fun a => hErel SQ S t a hLQ)
      exact ⟨R, fun _ _ _ => hR⟩
    · exact ⟨0, fun hs ht hc => absurd ⟨hs, ht, hc⟩ hm⟩
  choose Rt hRt using htrip
  obtain ⟨Mt, hMt⟩ := StandardBruhatConstantTermData.exists_threshold_ge Rt
  obtain ⟨RE, hRE⟩ := hE
  obtain ⟨Rct, hRct⟩ := bQ.exists_threshold_constantTerm_eisenstein_sum D (hK' (idx J)) hKmin
    hKmax rho hsmooth hrho v (fun l => (hv l).1) b
  refine ⟨max RE (max Rct Mt), fun lam hlam => ?_⟩
  have hco := hreg_to _ lam hlam
  have hmono : ∀ R ≤ max RE (max Rct Mt), ∀ α ∈ simpleRelativeRoots 𝓕.i 𝓕.ν, α ∉ (idx J).val →
      R < RealTorusSpace.pair 𝓕.T (𝓕.torusRestrictReal (idx J) (parameterRealPart F _ lam))
        (ArthurTruncation.corootVector (i := i) D α) :=
    fun R hR α hα hαJ => lt_of_le_of_lt hR (hco α hα hαJ)
  have hM : φM SQ lam = ∑ x ∈ Finset.univ.filter (fun x : bQ.Index => bQ.sourceIndex x = idx J),
      ∑ l, b l lam • bQ.summand hKmin x (v l) lam := by
    have hsum := bQ.sum_reduced_eq_sum_fullSource D idx hidx Ω w cw π hπ hw hinj hexh Reg hReg
      lam₀ hlam₀ (fun S t => ∑ a, coeff S t a lam • Erel SQ S t a (wpar S t lam))
      (fun x => ∑ l, b l lam • bQ.summand hKmin x (v l) lam)
      (fun S t x hs ht hc => hRt ⟨⟨S, t⟩, x⟩ hs ht hc lam
        (hmono _ ((hMt _).trans ((le_max_right Rct Mt).trans (le_max_right RE _)))))
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun S _ => ?_
    apply Finset.sum_congr
    · apply Finset.ext
      intro t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hsub, hred⟩
        refine ⟨fun α hα => (hQval α).mpr (hsub hα), fun α hαQ hαS lam' hlam' => ?_⟩
        have h := hred α (Finset.mem_sdiff.mpr ⟨(hQval α).mp hαQ, hαS⟩) lam' hlam'
        rw [htS S] at h
        exact h
      · rintro ⟨hle, hred⟩
        refine ⟨fun α hα => (hQval α).mp (hle hα), fun α hα lam' hlam' => ?_⟩
        obtain ⟨hαQ, hαS⟩ := Finset.mem_sdiff.mp hα
        have h := hred α ((hQval α).mpr hαQ) hαS lam' hlam'
        rw [htS S]
        exact h
    · intro t _
      rfl
  have hEl : E lam = fun g => ∑ l, b l lam * (hK' (idx J)).eisensteinSeries (v l) lam g :=
    funext fun g => hRE lam (hreg_of RE lam (hmono RE (le_max_left _ _))) g
  constructor
  · refine hM.trans ?_
    exact Finset.sum_congr (Finset.ext fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fun _ _ => rfl
  · show 𝓕.constantTerm (𝓕.finsetIndex SQ) (E lam) - φM SQ lam = _
    have htotal := hRct lam (hmono Rct ((le_max_left Rct Mt).trans (le_max_right RE _)))
    rw [hEl, htotal, hM,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : bQ.Index => bQ.sourceIndex x = idx J), add_sub_cancel_left]
    exact Finset.sum_congr (Finset.ext fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fun _ _ => rfl

end Langlands.Global
