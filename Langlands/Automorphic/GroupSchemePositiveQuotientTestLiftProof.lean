import Langlands.Automorphic.GroupSchemePositiveQuotientTestLiftStatement
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.Global.AdelicArchimedeanCharacterLog
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Normalized smooth central cutoff for quotient tests -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Manifold ContDiff

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

private theorem contMDiff_characterLog_slice {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (χ : rationalCharacters G)
    (b : FiniteAdelicGroupPoints F G) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℝ) ∞
      (fun a => characterLog F G (pair F G a b) χ) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let s := characterRegularFunction F G χ
  have hs : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℝ) ∞ (archimedeanLogRegular F G s) := by
    intro a
    apply contMDiffAt_archimedeanLogRegular F G hsmooth
    intro v
    rw [show s = characterRegularFunction F G χ from rfl, ← characterUnits_val_eq_evaluation]
    exact Units.ne_zero (Units.map (Pi.evalMonoidHom _ v)
      (characterUnits F G χ.toMul (CommAlgCat.of F (InfiniteAdeleRing F)) a))
  refine (hs.add (contMDiff_const (c := characterLog F G (ofFinite F G b) χ))).congr ?_
  intro a
  have hp : ofInfinite F G a * ofFinite F G b = pair F G a b := by
    simp only [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]
  rw [← hp, characterLog_mul]
  change characterLog F G (ofInfinite F G a) χ + characterLog F G (ofFinite F G b) χ =
    archimedeanLogRegular F G s a + characterLog F G (ofFinite F G b) χ
  rw [characterLog_apply_ofInfinite]
  rfl

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (hi : Function.Injective (characterRestrict i))
  [(characterRestrict i).range.FiniteIndex]
  {I : Type u} [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)

private theorem contMDiff_positiveFactor_slice {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (b : FiniteAdelicGroupPoints F G) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, I → ℝ) ∞
      (fun a => (positiveLogCoordinateEquiv F T I e
        (positiveFactor F G T i hi I e (pair F G a b))).toAdd) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  apply contMDiff_pi_module_iff.mpr
  intro j
  let ψ := coordinateCharacter F I T e j
  let χ := characterIndexLift F G T.toGrp i hi ψ
  have heq (a : InfiniteAdelicGroupPoints F G) :
      (positiveLogCoordinateEquiv F T I e
        (positiveFactor F G T i hi I e (pair F G a b))).toAdd j =
        ((characterRestrict i).range.index : ℝ)⁻¹ * characterLog F G (pair F G a b) χ := by
    let g := pair F G a b
    have hlog : positiveLogEquiv F T I e (positiveFactor F G T i hi I e g) =
        (restrictionLogEquiv F G T i hi).symm (characterLogHom F G g) := by
      apply (restrictionLogEquiv F G T i hi).injective
      change positiveAmbientLogEquiv F G T i hi I e (positiveFactor F G T i hi I e g) = _
      rw [positiveFactor_apply, ContinuousMulEquiv.apply_symm_apply,
        ContinuousMulEquiv.apply_symm_apply]
    change (positiveLogEquiv F T I e (positiveFactor F G T i hi I e g)).toAdd ψ = _
    rw [hlog]
    exact realCharacterDualExtend_apply F G T.toGrp i hi _ ψ
  exact ((contMDiff_const (c := ((characterRestrict i).range.index : ℝ)⁻¹)).mul
    (contMDiff_characterLog_slice hsmooth χ b)).congr heq

/-- A normalized smooth bump in the positive logarithmic coordinates lifts each test. -/
theorem groupSchemePositiveQuotientTestLift : GroupSchemePositiveQuotientTestLiftStatement.{u} := by
  intro F _ _ G _ _ hG T i hi _ I _ e hc f hf
  let hsmooth := hG.smoothDimension_spec
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let μA := normalizedPositiveHaarMeasure F G T i hi I e hc
  let : μA.IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure F G T i hi I e hc
  let logCoord := (positiveLogCoordinateEquiv F T I e).toHomeomorph
  let β : ContDiffBump (0 : I → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let b₀ : intrinsicSubgroup F T → ℝ := fun a => β (logCoord a).toAdd
  have hb₀ : Continuous b₀ := β.continuous.comp logCoord.continuous
  have hb₀c : HasCompactSupport b₀ := β.hasCompactSupport.comp_homeomorph logCoord
  let m := ∫ a, b₀ a ∂μA
  have hm : 0 < m := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := 1) hb₀
      (hb₀.integrable_of_hasCompactSupport hb₀c) (fun a => β.nonneg' (logCoord a).toAdd)
    change β ((positiveLogCoordinateEquiv F T I e) 1).toAdd ≠ 0
    rw [map_one]
    change β 0 ≠ 0
    rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)]
    exact one_ne_zero
  let b : intrinsicSubgroup F T → ℝ := fun a => b₀ a / m
  have hb : Continuous b := hb₀.div_const _
  have hbc : HasCompactSupport b := by
    have hmul : b = b₀ * fun _ => m⁻¹ := funext fun a => div_eq_mul_inv (b₀ a) m
    rw [hmul]
    exact hb₀c.mul_right
  have hmass : (∫ a, b a ∂μA) = 1 := by
    change (∫ a, b₀ a / m ∂μA) = 1
    rw [integral_div]
    exact div_self hm.ne'
  let p := normOneProjection F G T i hi I e hc
  let q := positiveFactor F G T i hi I e
  let D := normOneDecomposition F G T i hi I e
  let H : intrinsicSubgroup F T × normOneSubgroup F G → ℂ :=
    fun x => (b x.1 : ℂ) * f x.2
  have hHc : HasCompactSupport H := by
    let : T2Space (intrinsicSubgroup F T) := logCoord.symm.t2Space
    apply HasCompactSupport.of_support_subset_isCompact (hbc.prod f.hasCompactSupport)
    intro x hx
    change (b x.1 : ℂ) * f x.2 ≠ 0 at hx
    exact ⟨subset_tsupport _ (fun h => hx (by rw [h, Complex.ofReal_zero, zero_mul])),
      subset_tsupport _ (right_ne_zero_of_mul hx)⟩
  let h : C_c(AdelicGroupPoints F G, ℂ) :=
    ⟨⟨fun x => (b (q x) : ℂ) * f (p x),
      (Complex.continuous_ofReal.comp (hb.comp q.continuous)).mul
        (f.continuous.comp p.continuous)⟩, hHc.comp_homeomorph D.symm⟩
  obtain ⟨⟨_, hs, R, hRo, hR⟩, L, hLo, hL⟩ := hf
  let K := FiniteAdelicGroupPoints.compactOpenSubgroup F G
  let U := (L ⊓ R) ⊓ K.toSubgroup
  have hUo : IsOpen (U : Set (FiniteAdelicGroupPoints F G)) :=
    (hLo.inter hRo).inter K.isOpen
  have hUc : IsCompact (U : Set (FiniteAdelicGroupPoints F G)) :=
    (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup F G).of_isClosed_subset
      (U.isClosed_of_isOpen hUo) Set.inter_subset_right
  have hq (l : FiniteAdelicGroupPoints F G) (hl : l ∈ U) : q (ofFinite F G l) = 1 := by
    let n : normOneSubgroup F G := ⟨ofFinite F G l,
      compactSubgroup_le_normOneSubgroup F G (U.map (ofFinite F G).toMonoidHom)
        (hUc.image (ofFinite F G).continuous) ⟨l, hl, rfl⟩⟩
    exact positiveFactor_normOne F G T i hi I e n
  refine ⟨h, ⟨⟨h.continuous, fun y => ?_, U, hUo, ?_⟩, h.hasCompactSupport, U, hUo, ?_⟩, ?_⟩
  · apply (isPlotSmooth_iff_contMDiff F G hsmooth _).mpr
    have hβ : ContDiff ℝ ∞ (fun z : I → ℝ => ((β z / m : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (β.contDiff.div_const _)
    let bSlice (a : InfiniteAdelicGroupPoints F G) := (b (q (pair F G a y)) : ℂ)
    let fSlice (a : InfiniteAdelicGroupPoints F G) := f (p (pair F G a y))
    have hbSlice : ContMDiff 𝓘(ℝ, smoothModel F hG.smoothDimension) 𝓘(ℝ, ℂ) ∞ bSlice :=
      hβ.contMDiff.comp (contMDiff_positiveFactor_slice i hi e hsmooth y)
    have hfSlice : ContMDiff 𝓘(ℝ, smoothModel F hG.smoothDimension) 𝓘(ℝ, ℂ) ∞ fSlice :=
      (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hs y)
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      ((contMDiff_prod_module_iff (fun a => (bSlice a, fSlice a))).mpr ⟨hbSlice, hfSlice⟩)
  · intro l hl x
    change (b (q (x * ofFinite F G l)) : ℂ) * f (p (x * ofFinite F G l)) =
      (b (q x) : ℂ) * f (p x)
    rw [map_mul q, hq l hl, mul_one, show f (p (x * ofFinite F G l)) = f (p x) from
      hR l hl.1.2 x]
  · intro l hl x
    change (b (q (ofFinite F G l * x)) : ℂ) * f (p (ofFinite F G l * x)) =
      (b (q x) : ℂ) * f (p x)
    rw [map_mul q, hq l hl, one_mul, show f (p (ofFinite F G l * x)) = f (p x) from
      hL l hl.1.1 x]
  · intro x
    have hh (a : intrinsicSubgroup F T) :
        h (positivePointMap F G T i a * x) = (b a : ℂ) * f x := by
      change (b (q (positivePointMap F G T i a * x)) : ℂ) *
        f (p (positivePointMap F G T i a * x)) = _
      rw [positiveFactor_mul_normOne, map_mul p, normOneProjection_positivePointMap,
        normOneProjection_normOne, one_mul]
    simp only [hh, integral_mul_const, integral_complex_ofReal]
    change Complex.ofReal (∫ a, b a ∂μA) * f x = f x
    rw [hmass, Complex.ofReal_one, one_mul]

end Langlands.Automorphic.GroupSchemeFunctions
