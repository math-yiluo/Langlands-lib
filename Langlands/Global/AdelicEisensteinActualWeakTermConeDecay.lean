import Langlands.Global.AdelicStandardConstantTermConeApproximation
import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicEisensteinWeakConstantTermApproximationReduction
import Langlands.Global.AdelicEisensteinConstantTermDecayProof
import Langlands.Global.AdelicEisensteinUniformTemperednessProof
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicSquareIntegrableConstantTermExponentSignsProof
import Langlands.Global.AdelicWeakConstantTermDirectness
import Langlands.Global.AdelicWavePacketChamberDecayReduction
import Langlands.Global.LocalWavePacketMainTermLimitProof

/-! # Cone decay for the actual weak constant term of an Eisenstein series -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions AdelicSiegelFactors
  PositiveRealTorus Langlands.Analysis.Meromorphic Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {I J : StandardIndex F G fam.i fam.ν}
  [Fintype (relativeWeylGroup fam.i)]
  {K : Subgroup (AdelicGroupPoints F G)}
  (hKI : IsIwasawaCompact (fam.p I) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

attribute [local instance] isClosedImmersion_p closedU
private local instance : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
private local instance : ∀ L, Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left :=
  fun L => (fam.rootPresentation L).mono_groupHom_f

local notation "r" => fam.rootPresentation I
local notation "hA" => (fam.isCompatible I).splitComponent.1.1.1
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "Param" => ComplexCharacterParameter F (fam.P I)
local notation "RealParam" => RealCharacterParameter F (fam.P I)
local notation "A" => AdelicGroupPoints F G
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "calc" => adelicDifferentialCommutator_of_smooth F G hsmooth

/-- In the reference compact, the exponential cone approximation of the continued
Eisenstein series holds with the actual weak constant term. The relative Eisenstein
sum realizing it is identified by the full-source Bruhat formula. -/
def EisensteinActualWeakTermConeDecayStatement : Prop :=
  IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K → IsIwasawaCompact (fam.p J) K →
  EisensteinWeakBruhatConstantTermStatement → EisensteinImaginaryContinuationStatement →
  AdelicAutomorphicExponentDecompositionStatement →
  IsMaximalCompactSubgroup F G K →
  (∀ L, IsMaximalCompactSubgroup F (fam.M L)
    (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
  IsClosedSubgroup rho →
  ∀ (φ : A → ℂ), IsSquareIntegrableInducedForm K hKI.isCompact rho hsmooth calc
      (fam.p I) (fam.iU I) (fam.l I) φ →
    ∀ (E : Param → A → ℂ) (DE : Set Param),
    Set.range (imaginaryParameter F (fam.P I)) ⊆ DE →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R, ∀ lam, (r).IsRegularParameter hA hT R lam → E lam = hKI.eisensteinSeries φ lam) →
    ∀ {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealParam) (C : Set (Fin n → ℝ)), IsCompact C →
    ∀ (Ts : CommGroupScheme (Spec (CommRingCat.of F))) (j : Ts ⟶ fam.T),
    IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν Ts j → (Δ \ J.val).Nonempty →
    ∀ (aperture : ℝ), 0 < aperture → ∀ (t : ℝ≥0ˣ) (Ω : Set A), IsCompact Ω →
      ∃ (B ε : ℝ), 0 ≤ B ∧ 0 < ε ∧
      ∀ x ∈ C, ∀ χ, fam.IsWeakConstantTerm hsmooth Kinf rho J (E (imaginaryParameter F (fam.P I) (e x))) χ →
      ∀ a ∈ weakSimpleRootChamber F Ts fam.T j G fam.i fam.ν t, ∀ w ∈ Ω, ∀ R : ℝ, 0 ≤ R →
        (∀ β ∈ Δ, |logNormHom F Ts a.val (j ≫ β)| ≤ R) →
        (∀ α ∈ Δ \ J.val, aperture * R ≤ logNormHom F Ts a.val (j ≫ α)) →
        let g := positiveMap F G fam.T fam.i Ts j a * w
        ‖E (imaginaryParameter F (fam.P I) (e x)) g - χ g‖ ≤
          B * Real.sqrt (siegelModulus F G fam.T fam.i fam.ν Ts j a) * Real.exp (-(ε * R))

set_option maxHeartbeats 8500000 in
theorem eisensteinActualWeakTermConeDecay :
    fam.EisensteinActualWeakTermConeDecayStatement (J := J) hKI rho hsmooth := by
  classical
  intro hKmin hKJ hWB hCont hDec hMax hMaxM hrho φ hφ E DE hDE hE hReg n e C hC Ts j hSetup hProper
    aperture hAp t Ω hΩ
  let b := (fam.nonempty_standardBruhatConstantTermData I J).some
  obtain ⟨k, cell, ψ, c, S, D, hDDE, hD, hDo, hc, hS, hSreg, hSbound⟩ :=
    b.fullSourceRelativeExpansion hKI hKmin rho hsmooth intertwiningSquareIntegrableExpansion
      hCont eisensteinUniformTemperedness hMax hMaxM hrho φ hφ E DE hDE hE hReg
  rw [Subsingleton.elim (Subtype.fintype (fun w : b.Index => b.sourceIndex w ≠ I))
    b.instFintypeProperSourceIndex] at hSreg
  obtain ⟨term, DT, hDT, hTerm, hTermReg, hWeak⟩ :=
    hWB F G fam I J b K hKI hKmin hMax hMaxM rho hsmooth hrho φ hφ r hA hT E DE hDE hE hReg
  let good (lam : Param) (g : A) := ∑ q, c q lam * S q lam g
  let hG := fam.connectedReductive
  let : FiniteDimensional ℂ Param := (hE 1).1
  let DW := if Nonempty b.FullSourceIndex then DT else DE
  have hDWo : IsOpenDenseInCoordinates DW := by
    by_cases h : Nonempty b.FullSourceIndex
    · simpa only [DW, ite_eq_left h] using (hTerm h.some 1).isOpenDenseInCoordinates
    · simpa only [DW, ite_eq_right h] using (hE 1).isOpenDenseInCoordinates
  have hDW : Set.range (imaginaryParameter F (fam.P I)) ⊆ DW := by
    by_cases h : Nonempty b.FullSourceIndex
    · simpa only [DW, ite_eq_left h] using hDT
    · simpa only [DW, ite_eq_right h] using hDE
  have hGood (g : A) : IsMeromorphicInCoordinatesOn (fun lam => good lam g) D := by
    refine UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum
      (f := fun q lam => c q lam * S q lam g) Finset.univ hDo fun q _ => ?_
    change IsMeromorphicInCoordinatesOn (c q * fun lam => S q lam g) D
    simpa only [Set.inter_self] using (hc q).mul (hS q g)
  have hTermSum (g : A) :
      IsMeromorphicInCoordinatesOn (fun lam => ∑ w : b.FullSourceIndex, term w lam g) DW := by
    refine UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum Finset.univ hDWo fun w _ => ?_
    simpa only [DW, ite_eq_left (show Nonempty b.FullSourceIndex from ⟨w⟩)] using hTerm w g
  obtain ⟨RE, hRE⟩ := hReg
  obtain ⟨RC, hRC⟩ := standardBruhatConstantTerm b hKI hKmin r hA hT rho hsmooth hMax hrho φ hφ.1
  let RS := hSreg.choose
  have hRS := hSreg.choose_spec
  obtain ⟨RT, hRT⟩ := hTermReg
  have hEq (g : A) : EqOn (fun lam => ∑ w : b.FullSourceIndex, term w lam g)
      (fun lam => good lam g) (DW ∩ D) := by
    let R := max (max RE RC) (max RS RT)
    refine (r).eqOn_of_regularParameter hA hT hG (hTermSum g) (hGood g) R (fun lam hlam => ?_)
    have hEreg := hRE lam (ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      ((le_max_left _ _).trans (le_max_left _ _)) hlam)
    have hCreg := (hRC lam (ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      ((le_max_right _ _).trans (le_max_left _ _)) hlam)).2.2
    have hSreg' := (hRS lam (ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      ((le_max_left _ _).trans (le_max_right _ _)) hlam)).2
    have hTreg := hRT lam (ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      ((le_max_right _ _).trans (le_max_right _ _)) hlam)
    have hSplit : (∑ w : b.FullSourceIndex, b.summand hKmin w.val φ lam g) +
        (∑ w : {w : b.Index // b.sourceIndex w ≠ I}, b.summand hKmin w.val φ lam g) =
          ∑ w : b.Index, b.summand hKmin w φ lam g := by
      rw [Subsingleton.elim b.instFintypeFullSourceIndex (Subtype.fintype (fun w => b.sourceIndex w = I)),
        Subsingleton.elim b.instFintypeProperSourceIndex (Subtype.fintype (fun w => b.sourceIndex w ≠ I))]
      exact Fintype.sum_subtype_add_sum_subtype (fun w => b.sourceIndex w = I)
        (fun w => b.summand hKmin w φ lam g)
    have hCT : fam.constantTerm J (E lam) g = ∑ w : b.Index, b.summand hKmin w φ lam g := by
      rw [hEreg, hCreg, Finset.sum_apply]
    rw [← hSplit] at hCT
    have hRemainder := congrFun hSreg' g
    simp only [Pi.sub_apply, Finset.sum_apply] at hRemainder
    rw [hCT] at hRemainder
    simp only [hTreg, good]
    exact add_right_cancel ((sub_eq_iff_eq_add.mp hRemainder).trans (add_comm _ _))
  have hActual (x : Fin n → ℝ) (χ : A → ℂ)
      (hχ : fam.IsWeakConstantTerm hsmooth Kinf rho J (E (imaginaryParameter F (fam.P I) (e x))) χ) :
      χ = good (imaginaryParameter F (fam.P I) (e x)) := by
    rw [hχ.unique (hWeak (e x)).2]
    funext g
    simpa only [Finset.sum_apply] using hEq g ⟨hDW (mem_range_self (e x)), hD (mem_range_self (e x))⟩
  have hE' (g : A) : IsMeromorphicInCoordinatesOn (fun lam => E lam g) D :=
    (hE g).congr_mono hDo hDDE (fun _ _ => rfl)
  have ht : (0 : ℝ≥0) < (t : ℝ≥0) := (Units.ne_zero t).bot_lt
  let t' : ℝ≥0ˣ := Units.mk0 (min (t : ℝ≥0) 1) (lt_min ht one_pos).ne'
  have ht't : t' ≤ t := Units.val_le_val.mp (min_le_left _ _)
  have ht'1 : t' ≤ 1 := Units.val_le_val.mp (min_le_right _ _)
  obtain ⟨ε, m, B, _, _, hε, _, _, _, _, _, hCent, hPoly, hCone⟩ :=
    b.standardWeakRemainderAssembly hKmin hKJ rho hsmooth r hA hT j hDec
      squareIntegrableConstantTermExponentSigns eisensteinUniformTemperedness eisensteinJointRootHyperplane.{0}
      hKI hMax hMaxM hrho φ hφ E D hD hE' ⟨RE, hRE⟩ hSetup aperture hAp
      n e C hC t' Ω hΩ k cell ψ c S hc hS hSreg (hSbound e C hC Ts j hSetup t' Ω hΩ)
  obtain ⟨α₀, hα₀, hα₀J⟩ := hProper
  obtain ⟨B₂, hB₂⟩ := ConeShiftDecay.exists_coneBound hG hSetup rho J.property hα₀ hα₀J
    hAp hε m B ht't ht'1 hΩ
  have hBot : fam.indexOfSimpleRoots ∅ = fam.bot := Subtype.ext (by simp [indexOfSimpleRoots, rootSet, bot])
  have hMin : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K :=
    fam.isIwasawaCompact_standardBot (hBot ▸ hKmin)
  let : IsClosedImmersion (Standard.unipotentHom fam.i fam.ν J.val).hom.hom.left :=
    Standard.isClosedSubgroup_unipotentHom fam.i fam.ν J.val
  let : IsAffine (Standard.unipotentScheme fam.i fam.ν J.val).X.left :=
    isAffine_left_of_isClosedSubgroup F _ (Standard.isClosedSubgroup_unipotentHom fam.i fam.ν J.val)
  obtain ⟨p, hp⟩ := eisensteinConstantTermDecay F G (fam.P I) (fam.M I) (fam.U I) (fam.A I)
    (fam.p I) (fam.iU I) (fam.l I) (fam.a I) r hA hT hG (fam.isUnipotentRadical I)
    K hKI rho hsmooth calc φ hMax hrho hφ E DE hDE hE ⟨RE, hRE⟩ n e C hC
    fam.T fam.i fam.ν Ts j hSetup hMin J.val J.property ⟨α₀, hα₀, hα₀J⟩
  obtain ⟨B₁, hB₁⟩ := hp t Ω hΩ 1
  obtain ⟨C₀, hC₀⟩ := ChamberDecay.exists_one_add_pow_mul_exp_neg_le (half_pos hAp) p
  let ε' := ε * aperture / 4
  have hε' : 0 < ε' := by dsimp only [ε']; positivity
  refine ⟨max B₁ 0 * max C₀ 0 + max B₂ 0, min ε' (aperture / 2), by positivity,
    lt_min hε' (half_pos hAp), ?_⟩
  intro x hx χ hχ a ha w hw R hR hRoot hAperture g
  let lam := imaginaryParameter F (fam.P I) (e x)
  have hCt : subgroupConstantTerm F (Standard.unipotentHom fam.i fam.ν J.val) (E lam) =
      fam.constantTerm J (E lam) := by
    apply congrFun
    exact subgroupConstantTerm_congr_range _ _
      ((Standard.isRepresentedBy_unipotentHom fam.i fam.ν J.val).2.trans
        (fam.range_radical_eq_standardUnipotent J).symm)
  have hFull := hB₁ x hx 1 (Subgroup.one_mem _) a ha w hw R (aperture * R) hRoot
    (fun α hα hn => hAperture α ⟨hα, hn⟩)
  simp only [one_mul] at hFull
  change ‖E lam (positiveMap F G fam.T fam.i Ts j a * w) -
    subgroupConstantTerm F (Standard.unipotentHom fam.i fam.ν J.val) (E lam)
      (positiveMap F G fam.T fam.i Ts j a * w)‖ ≤ _ at hFull
  rw [hCt] at hFull
  have hRem := hB₂ (fam.constantTerm J (E lam) - good lam) (hCent x hx) (hPoly x hx) (hCone x hx)
    1 (Subgroup.one_mem _) a ha w hw R hRoot (fun α hα hn => hAperture α ⟨hα, hn⟩)
  simp only [one_mul, Pi.sub_apply] at hRem
  rw [hActual x χ hχ]
  exact WeakConstantTermApproximation.norm_sub_le_of_split hR (Real.sqrt_nonneg _)
    (hC₀ R hR) hFull hRem

end Langlands.Global.StandardParabolicFamily
