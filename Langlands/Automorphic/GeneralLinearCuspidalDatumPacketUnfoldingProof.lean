import Langlands.Automorphic.BlockShapeLeviSliceFactors
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketGram
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketL2Pairing
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketUnfoldingStatement
import Langlands.Automorphic.GeneralLinearCuspidalDatumSectionCuspidalProof
import Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityProof
import Langlands.Global.AdelicNormOneCanonicalGram
import Langlands.Global.AdelicNormOneRadicalAverage
import Langlands.Global.AdelicRelativeRegularParameters
import Langlands.Global.AdelicStandardLeviCentralLift

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal ComplexConjugate Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  GeneralLinearGroupPoints GeneralLinearStandardFamily Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicBlockParabolic Langlands.Global.PrimitiveAdelicHeight
  Langlands.Global.PositiveRealTorus Langlands.Global.AdelicBlockEisensteinGeometry
  Langlands.Global.StandardParabolicFamily Langlands.Global.RepresentationGrowth Langlands.Analysis
open Langlands.Global.RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n)

local notation "𝕜" => CommRingCat.of F
local notation "GLG" => groupScheme (Fin n) 𝕜
local notation "A" => AdelicGroupPoints F GLG
local notation "fam" => family F n
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "P" => StandardParabolicFamily.P (family F n) J
local notation "p" => StandardParabolicFamily.p (family F n) J
local notation "K" => standardCompactPoints F n
local notation "Γ" => rationalSubgroup F GLG
local notation "ρ" => MatrixRepresentation.standard (Fin n) 𝕜
local notation "H" => adelicHeight F GLG ρ

private local instance : IsAffine (GLG).X.left := isAffine_groupScheme (Fin n) _
private local instance : LocallyOfFiniteType (GLG).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance (Q : StandardIndex F GLG (fam).i (fam).ν) :
    Mono (CommGroupScheme.groupHom ((fam).f Q)).hom.hom.left :=
  ((fam).rootPresentation Q).mono_groupHom_f

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

omit [CompactSpace (AdeleQuotient F)] in
private def datumPacketSection (φ : AdelicGL F n → ℂ) (h₀ : (Fin k → ℝ) → ℂ) (g : A) : ℂ :=
  φ (adelicHomeomorph F n g) *
    h₀ (cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g)))

omit [CompactSpace (AdeleQuotient F)] in
private theorem continuous_parabolicPeriodization_of_bound (hn : 0 < n)
    {f : A → ℂ} (hf : Continuous f) {b : ParabolicRationalCosets F p → ℝ} {e : ℝ}
    (hb : Summable b) (hb₀ : ∀ a, 0 ≤ b a) (he : 0 ≤ e)
    (hbound : ∀ (g : A) (a : ParabolicRationalCosets F p), ‖f (a.out.val * g)‖ ≤ b a * H g ^ e) :
    Continuous (parabolicRationalPeriodization p f) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  obtain ⟨C, hC, hCg⟩ := exists_compact_mem_nhds g
  obtain ⟨B, hB⟩ := (hC.image (continuous_adelicHeight F GLG ρ hn)).bddAbove
  let c := max B 1
  have hc : ContinuousOn (parabolicRationalPeriodization p f) C := by
    refine continuousOn_tsum (fun _ => (hf.comp (continuous_const.mul continuous_id)).continuousOn)
      (hb.mul_right (c ^ e)) fun a x hx => (hbound x a).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (zero_le_one.trans (one_le_adelicHeight F GLG ρ hn x))
      ((hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)) he) (hb₀ a)
  exact (hc g (mem_of_mem_nhds hCg)).continuousAt hCg

omit [CompactSpace (AdeleQuotient F)] in
private theorem parabolicPeriodization_rationalInvariant {f : A → ℂ}
    (hf : IsLeftInvariantUnder F GLG (rationalImage F p) f) :
    IsLeftInvariantUnder F GLG Γ (parabolicRationalPeriodization p f) := by
  intro δ hδ x
  have h := EisensteinConstantTerm.tsum_out_mul_left (Gr := Γ) («P» := rationalImage F p)
    (g := f) hf hδ x
  have hcosets : (rationalImage F p).subgroupOf Γ = parabolicRationalSubgroup F p := by
    rw [rationalImage_eq_map, parabolicRationalSubgroup]
  unfold EisensteinConstantTerm.AmbientCosets at h
  rw [hcosets] at h
  exact h

local notation "Λ" => parabolicRationalNormOneSubgroup p
local notation "QP" => LeftCosetSpace Λ
local notation "νP" => LeftCosetSpace.haarQuotientMeasure Λ (isDiscrete_parabolicRationalNormOneSubgroup p)
local notation "QG" => NormOneRationalQuotient F GLG
local notation "νG" => normOneRationalQuotientHaarMeasure F GLG

set_option maxHeartbeats 1800000 in
private theorem datumPacketSection_bounds (hn : 0 < n)
    {S : ∀ j, CuspidalOperatorRealization F (d j)}
    (hS : ∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j))
    {φ : AdelicGL F n → ℂ} (hφ : IsCuspidalDatumSection d hd S φ)
    (hCusp : (fam).IsCuspidalAlong J (φ ∘ adelicHomeomorph F n))
    {h₀ : (Fin k → ℝ) → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h₀) (hs : HasCompactSupport h₀) :
    let f := datumPacketSection d hd φ h₀
    Continuous f ∧
      IsLeftInvariantUnder F GLG (parabolicQuotientSubgroup F p ((fam).iU J) ((fam).l J)) f ∧
      IsLeftInvariantUnder F GLG (canonicalSubgroup F GLG) f ∧
      (∀ g, parabolicRationalPeriodization p f g = cuspidalDatumPacket d hd φ h₀
        (adelicHomeomorph F n g)) ∧
      Continuous (parabolicRationalPeriodization p f) ∧
      (∀ g : A, Summable (fun a : ParabolicRationalCosets F p => ‖f (a.out.val * g)‖)) ∧
      MemLp (fun q : QG => parabolicRationalPeriodization p (fun g => (‖f g‖ : ℂ)) q.out.val)
        2 νG := by
  classical
  intro f
  let hG := isConnectedReductive_generalLinear F (Fin n)
  let hK := isIwasawaCompact_p F n J
  let ψ : A → ℂ := φ ∘ adelicHomeomorph F n
  let r := (Fintype.equivFin ((fam).relativeSimpleRoots J)).symm
  let : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
  let : Countable Γ := EisensteinConstantTerm.countable_rationalSubgroup_ambient
  let : Countable (ParabolicRationalCosets F p) := inferInstance
  have hA := hφ.isAutomorphicOn hn hS hG.smoothDimension_spec
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  obtain ⟨R, hR⟩ := eisensteinGlobalMajorant F GLG P ((fam).M J) ((fam).U J) ((fam).A J)
    p ((fam).iU J) ((fam).l J) ((fam).a J) ((fam).rootPresentation J)
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 hG ((fam).isUnipotentRadical J) hK ρ hn hρ ψ hA.1 hA.2.2.2.2
  obtain ⟨lam, hlam⟩ := relativeRegularParameters_nonempty ((fam).rootPresentation J)
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 R
  obtain ⟨eJ, xJ, hRel, hDual, -⟩ := (fam).exists_relativeSplitHeightTransform J r
  obtain ⟨σ, hσ⟩ := (fam).exists_eq_of_relativeSplitDual J r eJ xJ xJ.surjective hRel hDual lam hlam.1
  obtain ⟨Φ, hΦi, hΦ⟩ := exists_cuspidalDatumCoordinates d hd hK r eJ xJ hRel hDual
  obtain ⟨u, e, hu, hu₀, he, hbound⟩ := hR _ hlam.2
  rw [← hσ] at hbound
  let profile := cuspidalDatumMellinProfile Φ h₀
  obtain ⟨hp, hpc⟩ := cuspidalDatumMellinProfile_contDiff_hasCompactSupport hΦi hh hs
  let a := compactHeightSpectralCoefficient profile σ
  let s := realToComplexParameter P (eJ σ)
  let eJ' := (2 * Real.pi) • eJ
  obtain ⟨ha, haInv⟩ := hK.mellinWeightedSection_compactHeight ψ eJ σ hp hpc
  have hM : hK.mellinWeightedSection ψ s eJ' volume a = f := by
    funext g
    rw [haInv g]
    change ψ g * h₀ (Φ (hK.mellinHeightCoordinates eJ g)) =
      ψ g * h₀ (cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd (adelicHomeomorph F n g)))
    rw [hΦ g]
  have hfc : Continuous f :=
    hM ▸ hK.continuous_mellinWeightedSection ψ hA.2.1.1 s eJ' volume a ha
  have hfi : IsLeftInvariantUnder F GLG
      (parabolicQuotientSubgroup F p ((fam).iU J) ((fam).l J)) f := by
    rw [← hM]
    exact hK.mellinWeightedSection_isLeftInvariantUnder_parabolicQuotient ((fam).iU J)
      ((fam).l J) ((fam).isUnipotentRadical J).1.isUnipotent hA.1 s eJ' volume a
  have hfP := (fam).isLeftInvariantUnder_rationalImage_of_le le_rfl hfi
  have hfU := (fam).radicalInvariant_of_parabolicQuotient J hfi
  have hSplit := hφ.isSplitComponentEquivariant hn hS
  have hfZ : IsLeftInvariantUnder F GLG (canonicalSubgroup F GLG) f := by
    intro z hz g
    obtain ⟨m, hm, hmz, hmδ⟩ := (fam).exists_canonical_lift_of_central J hz
    let mP := AdelicGroupPoints.map F ((fam).M J) P ((fam).l J) m
    have hmp : AdelicGroupPoints.map F P GLG p mP = z := by
      dsimp only [mP]
      rw [← map_comp_apply_of_hom]
      exact hmz
    have hψz := hSplit m hm g
    change ψ (AdelicGroupPoints.map F P GLG p mP * g) = _ at hψz
    rw [hmp, hmδ, one_mul] at hψz
    have hHeight : hK.mellinHeightCoordinates eJ (z * g) = hK.mellinHeightCoordinates eJ g := by
      rw [← hmp]
      unfold IsIwasawaCompact.mellinHeightCoordinates
      congr 1
      funext i
      have hRel' := hRel (Pi.single i 1)
      simp only [relativeParameterSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]
        at hRel'
      simp only [hK.height_map_mul, map_add, hRel' mP (hmp.symm ▸ hz), zero_add]
    rw [← hM, haInv, haInv, hψz, hHeight]
  have hPacket (g : A) : parabolicRationalPeriodization p f g =
      cuspidalDatumPacket d hd φ h₀ (adelicHomeomorph F n g) := by
    have hsum : Summable (fun c => ‖hK.eisensteinTerm ψ s g c‖) :=
      (hu.mul_right (H g ^ e)).of_nonneg_of_le (fun _ => norm_nonneg _) (hbound g)
    have hWave := compactHeightWavePacket_eq_cuspidalDatumPacket d hd hK eJ Φ hΦi hΦ φ hA.1
      hh hs σ g hsum
    change hK.shiftedEisensteinWavePacket ψ s eJ' volume a g = _ at hWave
    rw [hK.shiftedEisensteinWavePacket_eq_tsum_mellinWeightedSection ψ s eJ' volume a ha g hsum,
      hM] at hWave
    exact hWave
  let c := ∫ t, ‖a t‖
  have hc : 0 ≤ c := integral_nonneg fun _ => norm_nonneg _
  let b (q : ParabolicRationalCosets F p) := u q * c
  have hb : Summable b := hu.mul_right c
  have hb₀ (q) : 0 ≤ b q := mul_nonneg (hu₀ q) hc
  have hfBound (g : A) (q : ParabolicRationalCosets F p) :
      ‖f (q.out.val * g)‖ ≤ b q * H g ^ e := by
    let y : A := q.out.val * g
    have hPower (t) : ‖hK.heightPower (imaginaryParameter F P (eJ' t)) y‖ = 1 := by
      rw [hK.norm_heightPower, EisensteinLine.parameterRealPart_imaginaryParameter']
      simp
    have hInt : ‖∫ t, a t * hK.heightPower (imaginaryParameter F P (eJ' t)) y‖ ≤ c := by
      calc
        _ ≤ ∫ t, ‖a t * hK.heightPower (imaginaryParameter F P (eJ' t)) y‖ :=
          norm_integral_le_integral_norm _
        _ = c := by simp [c, hPower]
    rw [← hM]
    change ‖hK.eisensteinTerm ψ s g q *
      ∫ t, a t * hK.heightPower (imaginaryParameter F P (eJ' t)) y‖ ≤ (u q * c) * H g ^ e
    rw [norm_mul, mul_right_comm (u q) c]
    exact mul_le_mul (hbound g q) hInt (norm_nonneg _) ((norm_nonneg _).trans (hbound g q))
  have hSum (g : A) : Summable (fun q : ParabolicRationalCosets F p => ‖f (q.out.val * g)‖) :=
    (hb.mul_right (H g ^ e)).of_nonneg_of_le (fun _ => norm_nonneg _) (hfBound g)
  refine ⟨hfc, hfi, hfZ, hPacket,
    continuous_parabolicPeriodization_of_bound d hd hn hfc hb hb₀ he hfBound, hSum, ?_⟩
  let absSection (g : A) : ℂ := ‖f g‖
  have hAbsC : Continuous absSection := Complex.continuous_ofReal.comp hfc.norm
  have hAbsP : IsLeftInvariantUnder F GLG (rationalImage F p) absSection :=
    fun z hz g => congrArg (fun w : ℂ => (‖w‖ : ℂ)) (hfP z hz g)
  have hAbsNorm (g : A) : ‖absSection g‖ = ‖f g‖ := by
    simp [absSection]
  obtain ⟨V, hV⟩ := exists_continuousRational
    (parabolicPeriodization_rationalInvariant d hd hAbsP)
    (continuous_parabolicPeriodization_of_bound d hd hn hAbsC hb hb₀ he
      (fun g q => (hAbsNorm _).symm ▸ hfBound g q))
  have hVReal (g : A) : evaluate F GLG V g = (∑' q : ParabolicRationalCosets F p, ‖f (q.out.val * g)‖ : ℝ) := by
    rw [hV, parabolicRationalPeriodization, Complex.ofReal_tsum]
  have hV₀ (g : A) : 0 ≤ (∑' q : ParabolicRationalCosets F p, ‖f (q.out.val * g)‖) :=
    tsum_nonneg fun _ => norm_nonneg _
  have hVBound (g : A) : ‖evaluate F GLG V g‖ ≤ (∑' q, b q) * H g ^ e := by
    rw [hVReal, Complex.norm_real, Real.norm_of_nonneg (hV₀ g), ← tsum_mul_right]
    exact (hSum g).tsum_le_tsum (hfBound g) (hb.mul_right _)
  let hKmin := isIwasawaCompact_p F n (fam).bot
  let hKmax := AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact F n
  have hDecay := (fam).exists_uniformWeightedBound_of_cuspidalCompactSlices J hKmax
    (isMaximalCompactSubgroup_levi F n J) ρ hn hG.smoothDimension_spec ψ hA
    (fun k => (fam).isLeviCuspForm_inducingCompactSlice J hKmax ρ hG.smoothDimension_spec
      hρ hA hCusp k)
  let rel := (fam).relativeSplitPoint J
  let leviMap := AdelicGroupPoints.map F ((fam).M J) GLG ((fam).l J ≫ p)
  have hSlice (m : normOneSubgroup F ((fam).M J))
      (v : relativePositiveSubgroup ((fam).l J ≫ p) ((fam).a J))
      (k : K) :
      f (leviMap m.val * (rel v * k.val)) = ψ (leviMap m.val * (rel v * k.val)) * (profile ∘ xJ) v := by
    rw [← hM, haInv, (fam).mellinHeightCoordinates_relativeSplitSlice J hK eJ xJ hDual m v k]
    rfl
  have hPar := (fam).integrable_parabolicQuotient_compactSplitProfile J hKmin ρ hn V
    (tsum_nonneg hb₀) he hVBound f ψ (profile ∘ xJ) (hp.continuous.comp xJ.continuous)
    (hpc.comp_homeomorph xJ) hfc.measurable hfP hfU hSplit hSlice (hDecay e)
  have hParAbs : Integrable (fun q : QP => absSection q.out.val * conj (evaluate F GLG V q.out.val))
      νP := by
    refine (hPar.norm.ofReal («𝕜» := ℂ)).congr (Filter.Eventually.of_forall fun q => ?_)
    simp [hVReal, Real.norm_of_nonneg (hV₀ q.out.val), absSection, Complex.ofReal_mul]
  have hVC : Continuous (evaluate F GLG V) := V.property
  have hVI : IsLeftInvariantUnder F GLG Γ (evaluate F GLG V) := by
    rw [hV]
    exact parabolicPeriodization_rationalInvariant d hd hAbsP
  have hPair := (integral_parabolicRationalPeriodization_mul_conj p absSection (evaluate F GLG V)
    hAbsC.measurable hVC.measurable hAbsP hVI hParAbs).1
  refine memLp_two_of_integrable_selfPairing ?_ ?_
  · apply measurable_normOneQuotientRepresentative
      (f := fun g : normOneSubgroup F GLG => parabolicRationalPeriodization p absSection g.val)
    · rw [← hV]
      exact hVC.measurable.comp measurable_subtype_coe
    · intro z hz g
      exact parabolicPeriodization_rationalInvariant d hd hAbsP z.val
        (rationalNormOneSubgroupInclusion F GLG ⟨z, hz⟩).property g.val
  · simpa only [hV, starRingEnd_apply] using hPair

omit [CompactSpace (AdeleQuotient F)] in
private theorem parabolicPeriodization_centreInvariant {f : A → ℂ}
    (hf : IsLeftInvariantUnder F GLG (canonicalSubgroup F GLG) f) :
    IsLeftInvariantUnder F GLG (canonicalSubgroup F GLG) (parabolicRationalPeriodization p f) := by
  intro z hz g
  apply tsum_congr
  intro q
  rw [← mul_assoc, Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F GLG hz) q.out.val,
    mul_assoc, hf z hz]

omit [CompactSpace (AdeleQuotient F)] in
private theorem exists_canonicalClass_of_normOne {r : ℕ}
    (w : AdelicGroupPoints F (groupScheme (Fin (r + 1)) 𝕜) → ℂ)
    (hw : Continuous w)
    (hwΓ : IsLeftInvariantUnder F _ (rationalSubgroup F (groupScheme (Fin (r + 1)) 𝕜)) w)
    (hwZ : IsLeftInvariantUnder F _ (canonicalSubgroup F (groupScheme (Fin (r + 1)) 𝕜)) w)
    (hw₂ : MemLp (fun q : NormOneRationalQuotient F (groupScheme (Fin (r + 1)) 𝕜) => w q.out.val)
      2 (normOneRationalQuotientHaarMeasure F (groupScheme (Fin (r + 1)) 𝕜))) :
    ∃ (V : Langlands.Automorphic.ContinuousRationalFunctions F (r + 1))
      (v : Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin (r + 1)) 𝕜))),
      IsCanonicalGeneralLinearFormClass F r v V ∧
      ∀ g, Langlands.Automorphic.ContinuousRationalFunctions.evaluate F (r + 1) V
        (adelicHomeomorph F (r + 1) g) = w g := by
  let G := groupScheme (Fin (r + 1)) 𝕜
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let Γ₀ := positiveRationalSubgroup F G T i
  have hwInv (q : Γ₀) (g : AdelicGroupPoints F G) : w (q.val * g) = w g := by
    have hq : q.val ∈ canonicalSubgroup F G ⊔ rationalSubgroup F G := by
      rw [canonicalSubgroup_eq_imageSubgroup]
      exact q.property
    let : (canonicalSubgroup F G).Normal :=
      Subgroup.normal_of_le_center (canonicalSubgroup_le_center F G)
    obtain ⟨z, hz, q₀, hq₀, he⟩ := Subgroup.mem_sup_of_normal_left.mp hq
    rw [← he, mul_assoc, hwZ z hz, hwΓ q₀ hq₀]
  let h : C(PositiveRationalQuotient F G T i, ℂ) :=
    ⟨LeftCosetSpace.lift Γ₀ w hwInv, LeftCosetSpace.continuous_lift Γ₀ w hwInv hw⟩
  let E := normOneToPositiveQuotient F G T i
  have hEm : Measurable E := measurable_from_quotient.mpr
    ((LeftCosetSpace.measurable_mk Γ₀).comp measurable_subtype_coe)
  have hhm : Measurable h := measurable_from_quotient.mpr hw.measurable
  have hh₂ : MemLp h 2 (positiveRationalQuotientHaarMeasure F G T i) := by
    apply (memLp_map_measure_iff hhm.aestronglyMeasurable hEm.aemeasurable).mpr
    convert hw₂ using 1
    funext q
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  refine ⟨continuousGeneralLinearEquiv F (r + 1) (positiveQuotientContinuousPullback F G T i h),
    canonicalL2Equiv F G (hh₂.toLp h), ?_, fun g => ?_⟩
  · unfold IsCanonicalGeneralLinearFormClass
    rw [(canonicalL2Equiv F G).symm_apply_apply]
    exact ⟨h, rfl, hh₂.coeFn_toLp⟩
  · rw [evaluate_continuousGeneralLinearEquiv_at_point]
    rfl

local notation "A₁" => normOneSubgroup F GLG
local notation "Γ₁" => rationalNormOneSubgroup F GLG
local notation "Cosets" => EisensteinConstantTerm.AmbientCosets Γ₁ Λ

omit [CompactSpace (AdeleQuotient F)] in
private theorem parabolicPeriodization_out_mk {f : A → ℂ}
    (hf : IsLeftInvariantUnder F GLG (rationalImage F p) f) (x : A₁) :
    parabolicRationalPeriodization p f (LeftCosetSpace.mk Γ₁ x).out.val =
      parabolicRationalPeriodization p f x.val := by
  obtain ⟨z, hz, he⟩ := out_mk_eq_mul Γ₁ x
  rw [he]
  exact parabolicPeriodization_rationalInvariant d hd hf z.val
    (rationalNormOneSubgroupInclusion F GLG ⟨z, hz⟩).property x.val

omit [CompactSpace (AdeleQuotient F)] in
private theorem normOneParabolicRepresentative_apply {f : A → ℂ}
    (hf : IsLeftInvariantUnder F GLG (rationalImage F p) f) (c : Cosets) (x : A₁) :
    f (((normOneParabolicRationalCosetsEquiv (F := F) p c).out : Γ).val * x.val) =
      f ((c.out.val : A₁) * x).val := by
  let e := normOneParabolicRationalCosetsEquiv (F := F) p
  let a := rationalNormOneSubgroupInclusion F GLG c.out
  have hmk : Quotient.mk (QuotientGroup.rightRel (parabolicRationalSubgroup F p)) a = e c := by
    change e (Quotient.mk _ c.out) = e c
    rw [Quotient.out_eq]
  let v : Γ := (e c).out * a⁻¹
  have hv : v ∈ parabolicRationalSubgroup F p :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (hmk.trans (Quotient.out_eq _).symm))
  have hvP : v.val ∈ rationalImage F p := by
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hv
    exact ⟨r, hr⟩
  have he : ((e c).out : Γ).val * x.val = v.val * (a.val * x.val) := by
    simp only [v, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  change f (((e c).out : Γ).val * x.val) = f (a.val * x.val)
  rw [he, hf v.val hvP]

set_option maxHeartbeats 1200000 in
omit [CompactSpace (AdeleQuotient F)] in
private theorem normOneParabolicPairing_unfold {f : A → ℂ} (hf : Continuous f)
    (hfP : IsLeftInvariantUnder F GLG (rationalImage F p) f)
    (hSum : ∀ x : A, Summable (fun c : ParabolicRationalCosets F p => ‖f (c.out.val * x)‖))
    (hAbs₂ : MemLp (fun q : QG => parabolicRationalPeriodization p (fun x => (‖f x‖ : ℂ))
      q.out.val) 2 νG)
    {Y : QG → ℂ} (hY : Measurable Y) (hY₂ : MemLp Y 2 νG) :
    let g (x : A₁) := conj (f x.val) * Y (LeftCosetSpace.mk Γ₁ x)
    Integrable (fun q : QP => g q.out) νP ∧
      (∫ q : QG, conj (parabolicRationalPeriodization p f q.out.val) * Y q ∂νG) =
        ∫ q : QP, g q.out ∂νP := by
  classical
  intro g
  let e := normOneParabolicRationalCosetsEquiv (F := F) p
  let rep (c : Cosets) : A₁ := c.out.val
  let hΓ := isDiscrete_rationalNormOneSubgroup F GLG
  let T := LeftCosetSpace.fundamentalDomain Γ₁ hΓ
  let haar : Measure A₁ := Measure.haar
  have hle : Λ ≤ Γ₁ := (fam).parabolicRationalNormOneSubgroup_le J
  let : Countable Γ₁ := LeftCosetSpace.countable_of_isDiscrete Γ₁ hΓ
  let : Countable Λ := LeftCosetSpace.countable_of_isDiscrete Λ (hΓ.mono hle)
  have hT : MeasurableSet T := LeftCosetSpace.measurableSet_fundamentalDomain Γ₁ hΓ
  have hT' := LeftCosetSpace.fundamentalDomain_unique Γ₁ hΓ
  have hRepMem (c : Cosets) : rep c ∈ Γ₁ := c.out.property
  have hReps : ∀ a ∈ Γ₁, ∃! c, a * (rep c)⁻¹ ∈ Λ :=
    RankinSelbergGlobal.Unfolding.existsUnique_cosetRep Λ Γ₁
  have hgm : Measurable g :=
    (Complex.continuous_conj.measurable.comp (hf.measurable.comp measurable_subtype_coe)).mul
      (hY.comp (LeftCosetSpace.measurable_mk Γ₁))
  have hg (l : Λ) (x : A₁) : g (l.val * x) = g x := by
    have hlP : l.val.val ∈ rationalImage F p := by
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := l.property
      exact ⟨a, congrArg Subtype.val ha⟩
    change conj (f (l.val.val * x.val)) * Y (LeftCosetSpace.mk Γ₁ (l.val * x)) = _
    rw [hfP _ hlP, LeftCosetSpace.mk_subgroup_mul Γ₁ ⟨l.val, hle l.property⟩]
  have hEval (c : Cosets) (x : A₁) :
      f ((e c).out.val * x.val) = f (rep c * x).val :=
    normOneParabolicRepresentative_apply d hd hfP c x
  have hTsum (x : A₁) (u : ℂ → ℂ) :
      parabolicRationalPeriodization p (u ∘ f) x.val = ∑' c : Cosets, u (f (rep c * x).val) := by
    unfold parabolicRationalPeriodization
    rw [← e.tsum_eq]
    exact tsum_congr fun c => congrArg u (hEval c x)
  have hq (c : Cosets) (x : A₁) :
      LeftCosetSpace.mk Γ₁ (rep c * x) = LeftCosetSpace.mk Γ₁ x :=
    LeftCosetSpace.mk_subgroup_mul Γ₁ c.out x
  let absF (x : A) : ℂ := ‖f x‖
  let b (q : QG) : ℂ := parabolicRationalPeriodization p absF q.out.val * Y q
  have hb : Integrable b νG := hAbs₂.integrable_mul hY₂
  have habsP : IsLeftInvariantUnder F GLG (rationalImage F p) absF := by
    intro l hl x
    simp only [absF, hfP l hl x]
  have hAbs (x : A₁) :
      ∑' c, ‖g (rep c * x)‖ₑ = ‖b (LeftCosetSpace.mk Γ₁ x)‖ₑ := by
    have hs : Summable (fun c : Cosets => ‖f (rep c * x).val‖) := by
      simpa only [Function.comp_def, ← hEval] using (e.summable_iff.mpr (hSum x.val))
    have hValue : parabolicRationalPeriodization p absF x.val =
        (↑(∑' c : Cosets, ‖f (rep c * x).val‖) : ℂ) := by
      rw [Complex.ofReal_tsum]
      exact hTsum x (fun z => (‖z‖ : ℂ))
    change _ = ‖parabolicRationalPeriodization p absF
      (LeftCosetSpace.mk Γ₁ x).out.val * Y (LeftCosetSpace.mk Γ₁ x)‖ₑ
    rw [parabolicPeriodization_out_mk d hd habsP, hValue, enorm_mul, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun c => norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun c => norm_nonneg _) hs, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun c => by simp [g, hq c x]
  have hFinite : ∫⁻ x in T, ∑' c, ‖g (rep c * x)‖ₑ ∂haar ≠ ∞ := by
    simp_rw [hAbs]
    have hb' : (∫⁻ q, ‖b q‖ₑ ∂νG) ≠ ∞ :=
      (hasFiniteIntegral_iff_enorm.mp hb.hasFiniteIntegral).ne
    change (∫⁻ q, ‖b q‖ₑ ∂LeftCosetSpace.quotientMeasure Γ₁ haar T) ≠ ∞ at hb'
    rwa [LeftCosetSpace.quotientMeasure, lintegral_map' hb.aestronglyMeasurable.enorm
      (LeftCosetSpace.measurable_mk Γ₁).aemeasurable] at hb'
  obtain ⟨hInt, _, hEq⟩ :=
    EisensteinConstantTerm.integral_unfold haar hT hT' rep hRepMem hReps hgm hg hFinite
  have hDomain := EisensteinConstantTerm.isFundamentalDomain_iUnion_smul hle hT hT'
    rep hRepMem hReps haar
  have hMeasure : νP = LeftCosetSpace.quotientMeasure Λ haar (⋃ c, rep c • T) :=
    LeftCosetSpace.discreteQuotientMeasure_eq Λ (isDiscrete_parabolicRationalNormOneSubgroup p)
      haar hDomain
  rw [hMeasure]
  refine ⟨hInt, ?_⟩
  rw [hEq]
  let pair (q : QG) := conj (parabolicRationalPeriodization p f q.out.val) * Y q
  have hwm : Measurable (fun x : A₁ => parabolicRationalPeriodization p f x.val) :=
    Measurable.tsum fun c => hf.measurable.comp ((measurable_const_mul _).comp measurable_subtype_coe)
  have hwi (a : A₁) (ha : a ∈ Γ₁) (x : A₁) :
      parabolicRationalPeriodization p f (a * x).val = parabolicRationalPeriodization p f x.val :=
    parabolicPeriodization_rationalInvariant d hd hfP a.val
      (rationalNormOneSubgroupInclusion F GLG ⟨a, ha⟩).property x.val
  have hPair : Measurable pair := (Complex.continuous_conj.measurable.comp
    (measurable_comp_out Γ₁ _ hwm hwi)).mul hY
  change (∫ q, pair q ∂LeftCosetSpace.quotientMeasure Γ₁ haar T) = _
  rw [LeftCosetSpace.integral_quotientMeasure Γ₁ haar T pair hPair.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [pair]
  have hSumAt : parabolicRationalPeriodization p f x.val = ∑' c : Cosets, f (rep c * x).val := by
    simpa only [Function.id_comp, id_eq] using hTsum x id
  rw [parabolicPeriodization_out_mk d hd hfP, hSumAt, Complex.conj_tsum, ← tsum_mul_right]
  exact tsum_congr fun c => by simp [g, hq c x]

omit [CompactSpace (AdeleQuotient F)] in
private theorem parabolicPeriodization_memLp_of_abs {f : A → ℂ}
    (hf : IsLeftInvariantUnder F GLG (rationalImage F p) f)
    (hw : Continuous (parabolicRationalPeriodization p f))
    (hs : ∀ x : A, Summable (fun c : ParabolicRationalCosets F p => ‖f (c.out.val * x)‖))
    (hAbs₂ : MemLp (fun q : QG => parabolicRationalPeriodization p (fun x => (‖f x‖ : ℂ))
      q.out.val) 2 νG) :
    MemLp (fun q : QG => parabolicRationalPeriodization p f q.out.val) 2 νG := by
  have hm : Measurable (fun q : QG => parabolicRationalPeriodization p f q.out.val) := by
    apply measurable_normOneQuotientRepresentative
        (f := fun x : A₁ => parabolicRationalPeriodization p f x.val)
      (hw.measurable.comp measurable_subtype_coe)
    intro a ha x
    exact parabolicPeriodization_rationalInvariant d hd hf a.val
      (rationalNormOneSubgroupInclusion F GLG ⟨a, ha⟩).property x.val
  refine hAbs₂.norm.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  unfold parabolicRationalPeriodization
  rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun c => norm_nonneg _)]
  exact norm_tsum_le_tsum_norm (hs q.out.val)

omit [CompactSpace (AdeleQuotient F)] in
private def normOneL2Test (y : Lp ℂ 2 (canonicalMeasure F GLG)) (q : QG) : ℂ :=
  ((canonicalL2Equiv F GLG).symm y)
    (normOneToPositiveQuotient F GLG (canonicalTorus F GLG) (canonicalComponent F GLG) q)

omit [CompactSpace (AdeleQuotient F)] in
private theorem normOneL2Test_measurable_memLp (y : Lp ℂ 2 (canonicalMeasure F GLG)) :
    Measurable (normOneL2Test y) ∧ MemLp (normOneL2Test y) 2 νG := by
  let E := normOneToPositiveQuotient F GLG (canonicalTorus F GLG) (canonicalComponent F GLG)
  let u := ((canonicalL2Equiv F GLG).symm y).val
  have hE : Measurable E := measurable_from_quotient.mpr
    ((LeftCosetSpace.measurable_mk _).comp measurable_subtype_coe)
  exact ⟨u.stronglyMeasurable.measurable.comp hE,
    (memLp_map_measure_iff u.aestronglyMeasurable hE.aemeasurable).mp
      (Lp.memLp ((canonicalL2Equiv F GLG).symm y))⟩

omit [CompactSpace (AdeleQuotient F)] in
private theorem inner_eq_normOneL2Test {r : ℕ}
    {v y : Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin (r + 1)) 𝕜))}
    {V : Langlands.Automorphic.ContinuousRationalFunctions F (r + 1)}
    (hv : IsCanonicalGeneralLinearFormClass F r v V) :
    inner ℂ v y = ∫ q : NormOneRationalQuotient F (groupScheme (Fin (r + 1)) 𝕜),
      conj (Langlands.Automorphic.ContinuousRationalFunctions.evaluate F (r + 1) V
        (adelicHomeomorph F (r + 1) q.out.val)) * normOneL2Test y q
      ∂normOneRationalQuotientHaarMeasure F (groupScheme (Fin (r + 1)) 𝕜) := by
  let G := groupScheme (Fin (r + 1)) 𝕜
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  let E := normOneToPositiveQuotient F G T i
  let u := ((canonicalL2Equiv F G).symm v).val
  let z := ((canonicalL2Equiv F G).symm y).val
  let ν := normOneRationalQuotientHaarMeasure F G
  have hE : Measurable E := measurable_from_quotient.mpr
    ((LeftCosetSpace.measurable_mk _).comp measurable_subtype_coe)
  obtain ⟨V₀, hV₀, hv₀⟩ := hv
  rw [← (canonicalL2Equiv F G).symm.inner_map_map v y, MeasureTheory.L2.inner_def]
  change (∫ c, inner ℂ (u c) (z c) ∂Measure.map E ν) = _
  rw [integral_map hE.aemeasurable (u.aestronglyMeasurable.inner z.aestronglyMeasurable)]
  have hAE := ae_eq_comp hE.aemeasurable hv₀
  refine integral_congr_ae ?_
  filter_upwards [hAE] with q hq
  change u (E q) = V₀ (E q) at hq
  change inner ℂ (u (E q)) (z (E q)) = _ * z (E q)
  rw [RCLike.inner_apply, hq, mul_comm, ← hV₀, evaluate_continuousGeneralLinearEquiv_at_point]
  congr 2
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

set_option quotPrecheck false in
local notation "radU" => SubgroupFunctor.range ((fam).iU J ≫ p)
local notation "radN" => AdelicSubgroupPoints.adelicPoints F GLG radU
local notation "radΓ" => AdelicSubgroupPoints.rationalSubgroup F GLG radU
local notation "radD" => LeftCosetSpace.fundamentalDomain radΓ
  (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F GLG radU)
local notation "parD" => LeftCosetSpace.fundamentalDomain Λ (isDiscrete_parabolicRationalNormOneSubgroup p)

private local instance : IsClosedImmersion ((fam).iU J ≫ p).hom.hom.left := (fam).closedU J
private local instance : IsClosed (radN : Set A) :=
  AdelicSubgroupPoints.isClosed_adelicPoints_range F GLG ((fam).iU J ≫ p)
private local instance : CompactSpace (AdelicSubgroupPoints.RationalQuotient F GLG radU) :=
  (fam).compactSpace_radicalRationalQuotient J

local notation "radHaar" => AdelicSubgroupPoints.normalizedHaarMeasure F GLG radU
set_option quotPrecheck false in
local notation "radInclusion" => (AdelicSubgroupPoints.normOneInclusion F GLG radU).toMonoidHom

omit [CompactSpace (AdeleQuotient F)] in
private theorem mem_parabolicRationalNormOne_iff (x : A₁) :
    x ∈ Λ ↔ x.val ∈ rationalImage F p := by
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨rationalNormOne F P a, ⟨a, rfl⟩, Subtype.ext ha⟩

set_option maxHeartbeats 1400000 in
omit [CompactSpace (AdeleQuotient F)] in
private theorem normOneRadicalAverage {g : A₁ → ℂ} (hg : Measurable g)
    (hinv : ∀ l ∈ Λ, ∀ x, g (l * x) = g x)
    (hint : Integrable (fun q : QP => g q.out) νP) :
    let a (x : A₁) := ∫ v in radD, g (radInclusion v * x) ∂radHaar
    IntegrableOn a parD Measure.haar ∧
      (∫ x in parD, a x ∂Measure.haar) = ∫ q : QP, g q.out ∂νP := by
  intro a
  let u := (fam).iU J
  let R := rationalImage F p
  let haar : Measure A₁ := Measure.haar
  let hΛ := isDiscrete_parabolicRationalNormOneSubgroup p
  let hradΓ := AdelicSubgroupPoints.isDiscrete_rationalSubgroup F GLG radU
  let D := parD
  let C := radD
  let j := radInclusion
  let ν := radHaar
  let : Countable Λ := LeftCosetSpace.countable_of_isDiscrete Λ hΛ
  let : ν.IsHaarMeasure := AdelicSubgroupPoints.isHaarMeasure_normalizedHaarMeasure radU
  let hRight : (Measure.haar : Measure radN).IsMulRightInvariant :=
    AdelicSubgroupPoints.haar_isMulRightInvariant_of_compactRationalQuotient F GLG radU
  have hMeasRight : MeasurableConstSMul radNᵐᵒᵖ radN :=
    ⟨fun v => (continuous_mul_const (MulOpposite.unop v)).measurable⟩
  let : ν.IsMulRightInvariant :=
    @MeasureTheory.isMulRightInvariant_smul radN _ _ Measure.haar hMeasRight hRight
      (AdelicSubgroupPoints.quotientMassNormalizer F GLG radU)
  let : ν.IsInvInvariant := ConstantTermAverage.isInvInvariant_of_isMulRightInvariant ν
  have hR : (∀ w ∈ radΓ, (w : A) ∈ R) ∧
      ∀ l ∈ R, ∀ w ∈ radΓ, ∃ w' ∈ radΓ, (w' : A) = l * w * l⁻¹ := by
    refine ⟨fun w hw => rationalImage_comp_le u p ((mem_rationalSubgroup_range_iff (u ≫ p) w).mp hw),
      fun l hl w hw => ?_⟩
    have h := conj_mem_rationalImage p u ((fam).isUnipotentRadical J).1.isNormal hl
      ((mem_rationalSubgroup_range_iff (u ≫ p) w).mp hw)
    exact ⟨⟨_, rationalImage_le_adelicPoints (u ≫ p) h⟩,
      (mem_rationalSubgroup_range_iff (u ≫ p) _).mpr h, rfl⟩
  have hnorm : ∀ l ∈ R, ∀ w ∈ radN, l * w * l⁻¹ ∈ radN := by
    rintro _ ⟨x, rfl⟩ w hw
    exact conj_mem_adelicPoints_range p u ((fam).isUnipotentRadical J).1.isNormal _ hw
  let c (l : Λ) := ConstantTermAverage.conjEquiv F GLG radU R hnorm
    ⟨l.val.val, (mem_parabolicRationalNormOne_iff d hd l.val).mp l.property⟩
  have hcΓ (l : Λ) (v : radN) (hv : v ∈ radΓ) : c l v ∈ radΓ :=
    (ConstantTermAverage.mem_rationalSubgroup_conjEquiv_iff F GLG radU R hR hnorm _ _).mp hv
  have hcν (l : Λ) : MeasurePreserving (c l) ν ν :=
    (ConstantTermAverage.measurePreserving_conjEquiv F GLG radU R hR hnorm
      ⟨l.val.val, (mem_parabolicRationalNormOne_iff d hd l.val).mp l.property⟩).smul_measure _
  have hj : Measurable j := (AdelicSubgroupPoints.normOneInclusion F GLG radU).continuous.measurable
  have hjinj : Function.Injective j :=
    fun _ _ h => Subtype.ext (congrArg (fun x : A₁ => x.val) h)
  let s (z : A₁ × radN) : QP := LeftCosetSpace.mk Λ (j z.2 * z.1)
  have hs : Measurable s := (LeftCosetSpace.measurable_mk Λ).comp
    ((hj.comp measurable_snd).mul measurable_fst)
  have hmass : ν C = 1 := AdelicSubgroupPoints.normalizedHaarMeasure_fundamentalDomain radU
  have hmap : Measure.map s ((haar.restrict D).prod (ν.restrict C)) = νP := by
    ext S hS
    let χ (x : A₁) : ℝ≥0∞ := S.indicator 1 (LeftCosetSpace.mk Λ x)
    have hχ : Measurable χ := (measurable_one.indicator hS).comp (LeftCosetSpace.measurable_mk Λ)
    have hχinv (l : Λ) (x : A₁) : χ (l * x) = χ x := by
      dsimp only [χ]
      rw [LeftCosetSpace.mk_subgroup_mul]
    rw [Measure.map_apply hs hS, ← one_mul (νP S), ← hmass, ← lintegral_indicator_one (hs hS),
      show νP S = (haar.restrict D) (LeftCosetSpace.mk Λ ⁻¹' S) from
        Measure.map_apply (LeftCosetSpace.measurable_mk Λ) hS,
      ← lintegral_indicator_one ((LeftCosetSpace.measurable_mk Λ) hS),
      lintegral_prod _ (measurable_one.indicator (hs hS)).aemeasurable]
    change (∫⁻ x in D, ∫⁻ v in C, χ (j v * x) ∂ν ∂haar) = ν C * ∫⁻ x in D, χ x ∂haar
    exact FibreAverage.setLIntegral_fibreAverage haar Λ D
      (LeftCosetSpace.measurableSet_fundamentalDomain Λ hΛ)
      (LeftCosetSpace.fundamentalDomain_unique Λ hΛ) j hj hjinj radΓ
      (fun v hv => (mem_parabolicRationalNormOne_iff d hd (j v)).mpr (hR.1 v hv))
      (fun l v => c l v) (fun _ _ => Subtype.ext rfl) hcΓ ν hcν C
      (LeftCosetSpace.measurableSet_fundamentalDomain radΓ hradΓ)
      (LeftCosetSpace.isFundamentalDomain radΓ hradΓ ν) hχ hχinv
  let gQ := LeftCosetSpace.lift Λ g (fun l x => hinv l l.property x)
  have hgQ : Measurable gQ := measurable_from_quotient.mpr hg
  have hQout : (fun q : QP => g q.out) = gQ :=
    RankinSelbergGlobal.Unfolding.out_eq_lift Λ g (fun l x => hinv l l.property x)
  rw [hQout] at hint ⊢
  have hmp : MeasurePreserving s ((haar.restrict D).prod (ν.restrict C)) νP := ⟨hs, hmap⟩
  have hprod := hmp.integrable_comp_of_integrable hint
  refine ⟨hprod.integral_prod_left, ?_⟩
  calc
    _ = ∫ z, (gQ ∘ s) z ∂((haar.restrict D).prod (ν.restrict C)) := (integral_prod _ hprod).symm
    _ = ∫ q, gQ q ∂νP := by
      rw [← hmap]
      exact (integral_map hs.aemeasurable hgQ.aestronglyMeasurable).symm

omit [CompactSpace (AdeleQuotient F)] in
private theorem parabolicRationalNormOne_eq_inf :
    Λ = Γ₁ ⊓ (AdelicSubgroupPoints.adelicPoints F GLG (SubgroupFunctor.range p)).comap
      (normOneSubgroup F GLG).subtype := by
  ext x
  rw [mem_parabolicRationalNormOne_iff d hd x, Subgroup.mem_inf, Subgroup.mem_comap]
  constructor
  · intro hx
    exact ⟨(fam).parabolicRationalNormOneSubgroup_le J
      ((mem_parabolicRationalNormOne_iff d hd x).mpr hx), rationalImage_le_adelicPoints p hx⟩
  · rintro ⟨⟨b, rfl⟩, hb⟩
    obtain ⟨a, ha⟩ : ∃ a : RationalGroupPoints F P, (P).affinePointsTarget p _ a = b :=
      (rational_mem_adelicPoints_range_iff ((fam).isCompatible J).parabolic.isClosedSubgroup b).mp hb
    exact ⟨a, (map_rational p a).trans (congrArg (rational F GLG) ha)⟩

set_option maxHeartbeats 1300000 in
omit [CompactSpace (AdeleQuotient F)] in
private theorem normOneParabolicPairing_period {f : A → ℂ} (hf : Continuous f)
    (hfU : IsLeftInvariantUnder F GLG (parabolicQuotientSubgroup F p ((fam).iU J) ((fam).l J)) f)
    (hSum : ∀ x : A, Summable (fun c : ParabolicRationalCosets F p => ‖f (c.out.val * x)‖))
    (hAbs₂ : MemLp (fun q : QG => parabolicRationalPeriodization p (fun x => (‖f x‖ : ℂ))
      q.out.val) 2 νG)
    (y : Lp ℂ 2 (canonicalMeasure F GLG)) :
    let a (x : A₁) := conj (f x.val) * subgroupPositivePeriod F GLG
      (canonicalTorus F GLG) (canonicalComponent F GLG) radU ((canonicalL2Equiv F GLG).symm y) x
    IntegrableOn a parD Measure.haar ∧
      (∫ q : QG, conj (parabolicRationalPeriodization p f q.out.val) * normOneL2Test y q ∂νG) =
        ∫ x in parD, a x ∂Measure.haar := by
  intro a
  let Y := normOneL2Test y
  let g (x : A₁) := conj (f x.val) * Y (LeftCosetSpace.mk Γ₁ x)
  let φ := (canonicalL2Equiv F GLG).symm y
  have hfP := (fam).isLeftInvariantUnder_rationalImage_of_le le_rfl hfU
  obtain ⟨hY, hY₂⟩ := normOneL2Test_measurable_memLp y
  obtain ⟨hInt, hUnfold⟩ := normOneParabolicPairing_unfold d hd hf hfP hSum hAbs₂ hY hY₂
  have hg : Measurable g :=
    (Complex.continuous_conj.measurable.comp (hf.measurable.comp measurable_subtype_coe)).mul
      (hY.comp (LeftCosetSpace.measurable_mk Γ₁))
  have hinv (l : A₁) (hl : l ∈ Λ) (x : A₁) : g (l * x) = g x := by
    change conj (f (l.val * x.val)) * Y (LeftCosetSpace.mk Γ₁ (l * x)) = _
    rw [hfP _ ((mem_parabolicRationalNormOne_iff d hd l).mp hl),
      LeftCosetSpace.mk_subgroup_mul Γ₁ ⟨l, (fam).parabolicRationalNormOneSubgroup_le J hl⟩]
  let a₀ (x : A₁) := ∫ v in radD, g (radInclusion v * x) ∂radHaar
  have hAvg : IntegrableOn a₀ parD Measure.haar ∧
      (∫ x in parD, a₀ x ∂Measure.haar) = ∫ q : QP, g q.out ∂νP :=
    normOneRadicalAverage d hd hg hinv hInt
  have heq : a₀ = a := by
    funext x
    let period := subgroupPositivePeriodIntegrand F GLG (canonicalTorus F GLG)
      (canonicalComponent F GLG) radU φ x
    have hmk (v : radN) : period (LeftCosetSpace.mk radΓ v) =
        Y (LeftCosetSpace.mk Γ₁ (radInclusion v * x)) :=
      subgroupPositivePeriodIntegrand_mk F GLG _ _ radU φ x v
    have hperiod : Measurable period := by
      apply measurable_from_quotient.mpr
      change Measurable (fun v => period (LeftCosetSpace.mk radΓ v))
      simp_rw [hmk]
      exact hY.comp ((LeftCosetSpace.measurable_mk Γ₁).comp
        ((AdelicSubgroupPoints.normOneInclusion F GLG radU).continuous.measurable.mul_const x))
    calc
      a₀ x = ∫ v in radD, conj (f x.val) * period (LeftCosetSpace.mk radΓ v) ∂radHaar := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        change conj (f (v.val * x.val)) * Y (LeftCosetSpace.mk Γ₁ (radInclusion v * x)) =
          conj (f x.val) * period (LeftCosetSpace.mk radΓ v)
        rw [(fam).radicalInvariant_of_parabolicQuotient J hfU v x.val, hmk]
      _ = a x := by
        rw [integral_const_mul]
        change _ = conj (f x.val) * ∫ q, period q
          ∂AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F GLG radU
        rw [EisensteinConstantTerm.normalizedRationalQuotientHaarMeasure_eq_quotientMeasure,
          LeftCosetSpace.integral_quotientMeasure _ _ _ _ hperiod.aestronglyMeasurable]
  rw [heq] at hAvg
  exact ⟨hAvg.1, hUnfold.trans hAvg.2.symm⟩

set_option maxHeartbeats 3100000 in
/-- Unfolding of a cuspidal-datum pseudo-Eisenstein packet against a canonical `L²` class. -/
theorem generalLinearCuspidalDatumPacketUnfolding :
    GeneralLinearCuspidalDatumPacketUnfoldingStatement := by
  intro F _ _ _ r k d hd S hS φ h₀ hφ hh hs
  let G := groupScheme (Fin (r + 1)) (CommRingCat.of F)
  let familyGL := family F (r + 1)
  let idx := blockIndex F (r + 1) (cuspidalDatumShape d hd)
  let proj := familyGL.p idx
  let f := datumPacketSection d hd φ h₀
  let w := parabolicRationalPeriodization proj f
  obtain ⟨hf, hfU, hfZ, hPacket, hw, hSum, hAbs₂⟩ :=
    datumPacketSection_bounds d hd (Nat.succ_pos r) hS hφ
      (generalLinearCuspidalDatumSectionCuspidal F d hd S φ hφ) hh hs
  have hfP := familyGL.isLeftInvariantUnder_rationalImage_of_le le_rfl hfU
  obtain ⟨V, v, hv, hV⟩ := exists_canonicalClass_of_normOne w hw
    (parabolicPeriodization_rationalInvariant d hd hfP) (parabolicPeriodization_centreInvariant d hd hfZ)
    (parabolicPeriodization_memLp_of_abs d hd hfP hw hSum hAbs₂)
  refine ⟨V, v, 1, zero_lt_one, fun x => ?_, hv, ?_⟩
  · obtain ⟨g, rfl⟩ := (adelicHomeomorph F (r + 1)).surjective x
    exact (hV g).trans (hPacket g)
  intro P' hShape y
  have hRange : SubgroupFunctor.range proj = P'.val.val := by
    rw [show SubgroupFunctor.range proj = blockShapeParabolic (cuspidalDatumShape d hd) (CommRingCat.of F)
      from range_p_blockIndex F (r + 1) (cuspidalDatumShape d hd),
      hShape, standardBlockWeight_eq_blockShapeWeight, blockParabolic_blockShapeWeight]
  have hGrp : parabolicRationalNormOneSubgroup proj = generalLinearParabolicRationalNormOne F r P' := by
    rw [parabolicRationalNormOne_eq_inf d hd, hRange]
    rfl
  let fd (s : {s : Subgroup (normOneSubgroup F G) // IsDiscrete (s : Set (normOneSubgroup F G))}) :=
    LeftCosetSpace.fundamentalDomain s.val s.property
  have hDom := congrArg fd (Subtype.ext hGrp :
    (⟨_, isDiscrete_parabolicRationalNormOneSubgroup proj⟩ :
      {s : Subgroup (normOneSubgroup F G) // IsDiscrete (s : Set (normOneSubgroup F G))}) =
        ⟨_, isDiscrete_generalLinearParabolicRationalNormOne F r P'⟩)
  let radical := SubgroupFunctor.range (familyGL.iU idx ≫ proj)
  have hRad :
      properRationalParabolicRadicals parabolicDynamic
        (isConnectedReductive_generalLinear F (Fin (r + 1))) P' = radical :=
    rationalParabolicRadical_eq parabolicDynamic _ P'.val
      (familyGL.isCompatible idx).parabolic hRange
      (familyGL.isUnipotentRadical idx).1
  let a (x : normOneSubgroup F G) := conj (f x.val) * subgroupPositivePeriod F G
    (canonicalTorus F G) (canonicalComponent F G) radical ((canonicalL2Equiv F G).symm y) x
  have hIdent : a = cuspidalDatumUnfoldedIntegrand d hd P' y φ h₀ := by
    funext x
    have hPeriod :
        properParabolicPositivePeriod F G parabolicDynamic
          (isConnectedReductive_generalLinear F (Fin (r + 1))) (canonicalTorus F G)
          (canonicalComponent F G) P' ((canonicalL2Equiv F G).symm y) x =
        subgroupPositivePeriod F G (canonicalTorus F G) (canonicalComponent F G)
          radical ((canonicalL2Equiv F G).symm y) x := by
      rw [properParabolicPositivePeriod_eq_subgroupPositivePeriod]
      exact subgroupPositivePeriod_congr F G _ _ _ _ hRad _ _
    unfold a cuspidalDatumUnfoldedIntegrand
    rw [hPeriod]
    congr 1
    change conj (datumPacketSection d hd φ h₀ x.val) = conj (cuspidalDatumNormOneProfile d hd φ h₀ x)
    rw [datumPacketSection, cuspidalDatumNormOneProfile, mul_comm]
  obtain ⟨hInt, hEq⟩ := normOneParabolicPairing_period d hd hf hfU hSum hAbs₂ y
  change IntegrableOn a (fd ⟨_, isDiscrete_parabolicRationalNormOneSubgroup proj⟩) Measure.haar at hInt
  change (∫ q : NormOneRationalQuotient F G, conj (w q.out.val) * normOneL2Test y q
    ∂normOneRationalQuotientHaarMeasure F G) =
      ∫ x in fd ⟨_, isDiscrete_parabolicRationalNormOneSubgroup proj⟩, a x ∂Measure.haar at hEq
  rw [hIdent, hDom] at hInt hEq
  refine ⟨hInt, ?_⟩
  rw [inner_eq_normOneL2Test hv, Complex.ofReal_one, one_mul]
  simpa only [hV] using hEq

end Langlands.Automorphic.DiscreteHeckeIsolation
