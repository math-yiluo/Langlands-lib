import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactChartContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardBlockModel
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedPairReducedIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedPairBoundaryInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence

/-! Closed-cone normalized holomorphy for the actual exchange of a size-two real standard
block and a character, in either order. -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean
namespace RealMixedPair

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open LeviTensor RealCharacterInducedSwap RealBlockMultiplierAnalytic
open RealInducedSwapLieLimit (moved moved_weight moved_exponent)
open RealExponentDeformation (ext_of_eqOn)
open GramFormula PrincipalSeries

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

private def data (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) : Fin 2 → RealBlock :=
  if b then ![.induced d, .character c] else ![.character c, .induced d]

/-- The actual smooth singleton standard blocks in the two possible source orders. -/
def blocks (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) : Blocks ℝ (shape b) :=
  realStandardSingletonBlocks (shape b) (data b c d)

private theorem data_rank (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (i : Fin 2) :
    (data b c d i).rank = (shape b).size i := by
  cases b <;> fin_cases i <;> rfl

private theorem blocks_admissible (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData)
    (i : Fin 2) : ((blocks b c d) i).IsIrreducibleAdmissible := by
  cases b <;> fin_cases i
  · exact isIrreducibleAdmissible_realStandardBlock_singleton (.character c)
  · exact isIrreducibleAdmissible_realStandardBlock_singleton (.induced d)
  · exact isIrreducibleAdmissible_realStandardBlock_singleton (.induced d)
  · exact isIrreducibleAdmissible_realStandardBlock_singleton (.character c)

private theorem blocks_parameters (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData)
    (hd : 0 < d.weight) : IsBlockParameters realParameterSystem (blocks b c d) (fun i => [data b c d i]) := by
  intro i
  cases b <;> fin_cases i <;> apply isRealLanglandsParameter_realStandardBlock_singleton <;>
    intro e he <;> cases he <;> exact hd

private def movedChar (b : Bool) (c : RealCharacterData) (s : Fin 2 → ℂ) : RealCharacterData :=
  RealJacquetFrobenius.charData c.parity (c.exponent + s (if b then 1 else 0))

private def movedBlock (b : Bool) (d : ComplexCharacterData) (s : Fin 2 → ℂ) : ComplexCharacterData :=
  moved d (s (if b then 0 else 1))

private theorem movedBlock_weight (b : Bool) (d : ComplexCharacterData) (s : Fin 2 → ℂ) :
    (movedBlock b d s).weight = d.weight := rfl

private theorem moved_relative (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (s : Fin 2 → ℂ) :
    relativeExponent b (movedChar b c s) (movedBlock b d s) = relativeExponent b c d + (s 0 - s 1) := by
  cases b
  · change c.exponent + s 0 - (d.exponent + s 1) = c.exponent - d.exponent + (s 0 - s 1)
    ring
  · change d.exponent + s 0 - (c.exponent + s 1) = d.exponent - c.exponent + (s 0 - s 1)
    ring

private theorem blocks_carrier (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (t : Fin 2 → ℂ) :
    inducedKFinite (blocks b c d) t = KF 3 (source b (movedChar b c t) (movedBlock b d t)) := by
  exact (inducedKFinite_realStandardSingletonBlocks (B := shape b) (data b c d)
    (data_rank b c d) t).trans (by cases b <;> rfl)

private theorem blockSwap_inversions :
    permutationInversions 2 blockSwap = {((0 : Fin 2), (1 : Fin 2))} :=
  permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)

private theorem pairL_denominator (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (u : ℂ) :
    (realPairLFactor [data b c d 0] [realParameterSystem.dual (data b c d 1)]).denominator u =
      gammaComplex.denominator (relativeExponent b c d + (d.weight.natAbs : ℂ) / 2 + u) := by
  cases b <;> simp [data, relativeExponent, realParameterSystem,
    Langlands.Global.RankinSelbergGlobal.RealLocalJacquet.dualBlock, realPairLFactor, realPairBlocks,
    RealBlock.tensor, realLFactor_singleton, RealBlock.lFactor, ComplexCharacterData.realInducedLFactor,
    ComplexCharacterData.lFactor, complexTateL, ReciprocalEntire.shift,
    ComplexCharacterData.twistReal, ComplexCharacterData.inverse, RealCharacterData.inverse, sub_eq_add_neg] <;>
    congr 1 <;> ring

private theorem coarseRatio_mul_shift (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (u : ℂ) :
    (realPairLFactor [data b c d 0] [realParameterSystem.dual (data b c d 1)]).denominator (1 + u) *
      coarseGammaRatio b c d u =
    (realPairLFactor [data b c d 0] [realParameterSystem.dual (data b c d 1)]).denominator u := by
  rw [pairL_denominator, pairL_denominator, coarseGammaRatio,
    gammaComplex_denominator_recurrence (relativeExponent b c d + (d.weight.natAbs : ℂ) / 2 + u)]
  rw [show relativeExponent b c d + (d.weight.natAbs : ℂ) / 2 + (1 + u) =
    relativeExponent b c d + (d.weight.natAbs : ℂ) / 2 + u + 1 by ring]
  ring

private theorem differentiable_parameter_product {ι : Type} [DecidableEq ι] [Fintype ι]
    {f : ι → (Fin 2 → ℂ) → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun t => ∏ i, f i t) := by
  intro t
  exact (HasFDerivAt.finsetProd (g' := fun i => fderiv ℂ (f i) t)
    fun i _ => (hf i t).hasFDerivAt).differentiableAt

private theorem differentiable_targetCharacter (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData)
    (aa : Fin 3 → ℝˣ) : Differentiable ℂ (fun t : Fin 2 → ℂ => principalSeriesCharacter ℝ 3
      (realPositionCharacter (expandedTarget b (movedChar b c t) (movedBlock b d t))) aa) := by
  let B' := permutedShape (shape b) blockSwap
  let x (i : Fin B'.length) := data b c d (blockSwap⁻¹ i)
  have hx (i : Fin B'.length) : (x i).rank = B'.size i := data_rank b c d (blockSwap⁻¹ i)
  have hlist (t : Fin 2 → ℂ) : realPositionCharacter (expandedTarget b (movedChar b c t) (movedBlock b d t)) =
      realPositionCharacter (realTwistedList x (permutedParameter blockSwap t)) := by
    cases b
    · exact posChar_lQ _ _
    · exact posChar_lP _ _
  unfold principalSeriesCharacter
  apply differentiable_parameter_product
  intro i
  apply Differentiable.mul_const
  let ia := B'.indexEquiv.symm i
  have hi : B'.indexEquiv ia = i := B'.indexEquiv.apply_symm_apply i
  have hc (t : Fin 2 → ℂ) := realPositionCharacter_twistedList x (permutedParameter blockSwap t)
    hx ia.1 ia.2 (aa i)
  rw [show (fun t : Fin 2 → ℂ => realPositionCharacter
      (expandedTarget b (movedChar b c t) (movedBlock b d t)) i (aa i)) =
    (fun t => realPositionCharacter [x ia.1] ia.2 (aa i) *
      ((‖(aa i : ℝ)‖ ^ Module.finrank ℝ ℝ : ℝ) : ℂ) ^ permutedParameter blockSwap t ia.1) from
    funext fun t => by
      rw [hlist t]
      have h := hc t
      change realPositionCharacter (realTwistedList x (permutedParameter blockSwap t))
        (B'.indexEquiv ia).val (aa i) = _ at h
      rwa [hi] at h]
  have ha : ((‖(aa i : ℝ)‖ ^ Module.finrank ℝ ℝ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.mpr (aa i).ne_zero)
  exact Differentiable.const_mul ((differentiable_apply (blockSwap⁻¹ ia.1)).const_cpow (.inl ha)) _

private theorem differentiable_targetInducingCharacter (b : Bool)
    (m : (permutedShape (shape b) blockSwap).Levi ℝ) :
    Differentiable ℂ (fun t : Fin 2 → ℂ =>
      (inducingCharacter (permutedShape (shape b) blockSwap) (permutedParameter blockSwap t) m)⁻¹) := by
  apply Differentiable.inv (h := fun t => inducingCharacter (permutedShape (shape b) blockSwap)
    (permutedParameter blockSwap t) m)
  · unfold inducingCharacter
    apply differentiable_parameter_product
    intro j
    have h : Differentiable ℂ (fun t : Fin 2 → ℂ => permutedParameter blockSwap t j) :=
      differentiable_apply (blockSwap⁻¹ j)
    exact (h.add_const _).const_cpow (.inl (Complex.ofReal_ne_zero.mpr
      (NNReal.coe_ne_zero.mpr (normalizedDeterminantAbs ℝ _ (m j)).ne_zero)))
  · intro t
    change inducingCharacter (permutedShape (shape b) blockSwap)
      (permutedParameter blockSwap t) m ≠ 0
    unfold inducingCharacter
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr
      (NNReal.coe_ne_zero.mpr (normalizedDeterminantAbs ℝ _ (m j)).ne_zero)))

set_option maxHeartbeats 1500000 in
private theorem exists_value_with_compact_formula
    (hex : UnnormalizedPresentationExistenceFor ℝ) (a : ℝˣ)
    (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (hd : 0 < d.weight) (s : Fin 2 → ℂ)
    (hs : 0 ≤ (relativeExponent b c d + (s 0 - s 1)).re) :
    ∃ A : InducedMap (B := shape b) (B' := permutedShape (shape b) blockSwap)
        (blocks b c d) s (permutedBlocks (B := shape b) blockSwap (blocks b c d))
        (permutedParameter (B := shape b) blockSwap s),
      IsNormalizedValue (B := shape b) realParameterSystem a blockSwap (blocks b c d) s A ∧
      ∃ w : ℂ, w ≠ 0 ∧ ∀ (f : inducedKFinite (B := shape b) (blocks b c d) s) (k : unitaryCompact ℝ 3),
        (A.1 f).val k.val = w * reducedNumerator b (movedChar b c s) (movedBlock b d s)
          ⟨f.val, blocks_carrier b c d s ▸ f.2⟩ k.val 0 := by
  let B := shape b
  let π := blocks b c d
  let μ := realParameterSystem.selfDualMeasure a
  let cs := movedChar b c s
  let ds := movedBlock b d s
  let z (t : Fin 2 → ℂ) := t 0 - t 1 - (s 0 - s 1)
  let pars (i : Fin 2) : List realParameterSystem.Param := [data b c d i]
  let ε (t : Fin 2 → ℂ) : ℂ := realParameterSystem.pairEpsilon
    (pars 0) ((pars 1).map realParameterSystem.dual) a (t 0 - t 1)
  let den (t : Fin 2 → ℂ) := reducedDenominator b cs ds (z t)
  let p (t : Fin 2 → ℂ) := coarseGammaRatio b cs ds (z t)
  have hD : 0 < ds.weight.natAbs := by simpa [ds, movedBlock_weight] using Int.natAbs_pos.mpr hd.ne'
  have hcenter : 0 ≤ (relativeExponent b cs ds).re := by simpa [cs, ds, moved_relative] using hs
  have hzd : Differentiable ℂ z := ((differentiable_apply 0).sub (differentiable_apply 1)).sub_const _
  have hεd : Differentiable ℂ ε := (realPairEpsilon_differentiable a _ _).comp
    ((differentiable_apply 0).sub (differentiable_apply 1))
  have hdend : Differentiable ℂ den := (reducedDenominator_differentiable b cs ds).comp hzd
  have hden₀ : den s ≠ 0 := by simpa [den, z] using (reducedDenominator_spec hD hcenter).1
  obtain ⟨U, hU⟩ := hex μ 3 B π (blocks_admissible b c d) blockSwap
  obtain ⟨K, hK⟩ := id hU
  let K₀ : ℝ := max K (max (s 0 - s 1).re
    ((d.weight.natAbs : ℝ) / 2 - (relativeExponent b c d).re))
  let C : Set (Fin 2 → ℂ) := { t | K₀ < (t 0 - t 1).re ∧
    (relativeExponent b c d + (t 0 - t 1)).im ≠ 0 }
  have hdiff : Continuous (fun t : Fin 2 → ℂ => t 0 - t 1) :=
    (continuous_apply 0).sub (continuous_apply 1)
  have hC : IsOpen C := (isOpen_lt continuous_const (Complex.continuous_re.comp hdiff)).inter
    (isOpen_ne_fun (Complex.continuous_im.comp (hdiff.const_add _)) continuous_const)
  have hCne : C.Nonempty := by
    let t : Fin 2 → ℂ := ![((K₀ + 1 : ℝ) : ℂ) +
      ((1 - (relativeExponent b c d).im : ℝ) : ℂ) * Complex.I, 0]
    refine ⟨t, ?_, ?_⟩
    · simp [t, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have h : (relativeExponent b c d + (t 0 - t 1)).im = 1 := by
        simp [t, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h]
      norm_num
  have hright (t : Fin 2 → ℂ) (ht : t ∈ C) := hK t (by
    change ∀ ij ∈ permutationInversions 2 blockSwap, K < (t ij.1 - t ij.2).re
    rw [blockSwap_inversions]
    intro ij hij
    obtain rfl := Finset.mem_singleton.mp hij
    exact (le_max_left _ _).trans_lt ht.1)
  have hratio (t : Fin 2 → ℂ) : p t = coarseGammaRatio b c d (t 0 - t 1) := by
    simp only [p, coarseGammaRatio, cs, ds, movedBlock_weight, moved_relative, z]
    congr 1
    ring
  have hnorm (t : Fin 2 → ℂ) :
      normalizingNumerator realParameterSystem blockSwap pars t * (p t * ε t) =
        normalizingDenominator realParameterSystem blockSwap pars a t := by
    rw [normalizingNumerator, normalizingDenominator, blockSwap_inversions,
      Finset.prod_singleton, Finset.prod_singleton]
    change (realPairLFactor [data b c d 0] [realParameterSystem.dual (data b c d 1)]).denominator
        (1 + t 0 - t 1) * (p t * ε t) =
      (realPairLFactor [data b c d 0] [realParameterSystem.dual (data b c d 1)]).denominator
        (t 0 - t 1) * ε t
    rw [hratio, add_sub_assoc, ← mul_assoc, coarseRatio_mul_shift]
  let α (t : Fin 2 → ℂ) := den t * (p t * ε t) * (U.den t)⁻¹
  have hα (t : Fin 2 → ℂ) (ht : t ∈ C) :
      (normalizingNumerator realParameterSystem blockSwap pars t * U.den t) * α t =
        den t * normalizingDenominator realParameterSystem blockSwap pars a t := by
    have htU : U.den t ≠ 0 := (hright t ht).1
    change (normalizingNumerator realParameterSystem blockSwap pars t * U.den t) * α t =
      den t * normalizingDenominator realParameterSystem blockSwap pars a t
    rw [← hnorm t]
    dsimp [α]
    field_simp [htU]
  let fs (f : inducedKFinite π 0) : KF 3 (source b cs ds) :=
    let f₀ := changeExponents B π 0 s f
    ⟨f₀.val, blocks_carrier b c d s ▸ f₀.2⟩
  let γ (m : (permutedShape B blockSwap).Levi ℝ) (t : Fin 2 → ℂ) :=
    (inducingCharacter (permutedShape B blockSwap) (permutedParameter blockSwap t) m)⁻¹
  let χ (aa : Fin 3 → ℝˣ) (t : Fin 2 → ℂ) := principalSeriesCharacter ℝ 3
    (realPositionCharacter (expandedTarget b (movedChar b c t) (movedBlock b d t))) aa
  let phase := haarPhase μ cs ds
  let G (f : inducedKFinite π 0) (m : (permutedShape B blockSwap).Levi ℝ)
      (aa : Fin 3 → ℝˣ) (κ : Langlands.GeneralLinear 3 ℝ) (t : Fin 2 → ℂ) :=
    γ m t * χ aa t * ε t * phase * reducedNumerator b cs ds (fs f) κ (z t)
  have hGd (f : inducedKFinite π 0) (m : (permutedShape B blockSwap).Levi ℝ)
      (aa : Fin 3 → ℝˣ) (κ : Langlands.GeneralLinear 3 ℝ) :
      Differentiable ℂ (G f m aa κ) :=
    ((((differentiable_targetInducingCharacter b m).mul (differentiable_targetCharacter b c d aa)).mul
      hεd).mul_const phase).mul ((reducedNumerator_differentiable b cs ds (fs f) κ).comp hzd)
  have hGC (f : inducedKFinite π 0) (k : unitaryCompact ℝ 3)
      (m : (permutedShape B blockSwap).Levi ℝ) (aa : Fin 3 → ℝˣ) (u : upperUnipotent 3 ℝ)
      (κ : Langlands.GeneralLinear 3 ℝ) (hκ : κ ∈ unitaryCompact ℝ 3)
      (hg : (permutedShape B blockSwap).leviEmbedding ℝ m * k.val =
        Iwasawa.diagonalUnits aa * u.val * κ) (t : Fin 2 → ℂ) (ht : t ∈ C) :
      G f m aa κ t = α t * U.chartNumerator t (compactRestriction f) k m := by
    let g := (permutedShape B blockSwap).leviEmbedding ℝ m * k.val
    change g = _ at hg
    let ft := changeExponents B π 0 t f
    let ct := movedChar b c t
    let dt := movedBlock b d t
    let f' : KF 3 (source b ct dt) := ⟨ft.val, blocks_carrier b c d t ▸ ft.2⟩
    have hflat : Set.EqOn f'.val (fs f).val (unitaryCompact ℝ 3) := by
      intro j hj
      have h := congrFun (congrFun (compactRestriction_changeExponents B π 0 t f) ⟨j, hj⟩) 1
      have h₀ := congrFun (congrFun (compactRestriction_changeExponents B π 0 s f) ⟨j, hj⟩) 1
      simpa [f', fs, ft, compactRestriction, slice, PrincipalSeries.inducingCharacter_one]
        using h.trans h₀.symm
    have hpos : 0 < (relativeExponent b ct dt - (dt.weight.natAbs : ℂ) / 2).re := by
      have h := (le_max_right (s 0 - s 1).re _).trans_lt ((le_max_right K _).trans_lt ht.1)
      simp only [ct, dt, moved_relative, movedBlock_weight, Complex.sub_re, Complex.add_re,
        Complex.div_ofNat_re, Complex.natCast_re] at h ⊢
      linarith
    have hz : z t ≠ 0 := by
      intro hz₀
      have h := congrArg Complex.re hz₀
      have hlt := (le_max_left (s 0 - s 1).re _).trans_lt ((le_max_right K _).trans_lt ht.1)
      simp [z] at h
      simp only [Complex.sub_re] at hlt
      linarith
    have hgap : relativeExponent b ct dt = relativeExponent b cs ds + z t := by
      simp only [ct, dt, cs, ds, moved_relative, z]
      ring
    have him : (relativeExponent b ct dt).im ≠ 0 := by simpa only [ct, dt, moved_relative] using ht.2
    let J (g' : Langlands.GeneralLinear 3 ℝ) :=
      ∫ x : InversionCoordinates B blockSwap → ℝ,
        f'.val (inversionIntegralArgument (B := B) blockSwap x g') ∂(Measure.pi fun _ => μ.measure)
    have hJ : J g = χ aa t * J κ := by
      have hG := (entireMap b ct dt 0 f').2.1.1.2 aa u κ
      change (entireMap b ct dt 0 f').val _ = χ aa t * _ at hG
      unfold J
      rw [integral_eq_entireMap b μ ct dt hpos him f' g, integral_eq_entireMap b μ ct dt hpos him f' κ, hg, hG]
      ring
    have hred := reducedCoefficient_eq_integral μ hD hcenter
      (by rfl : ct.parity = cs.parity) (by rfl : dt.weight = ds.weight)
      hgap hz hpos him hflat κ hκ
    have hred' : den t * p t * J κ = phase * reducedNumerator b cs ds (fs f) κ (z t) := hred
    have hchart : (U.den t)⁻¹ * U.chartNumerator t (compactRestriction f) k m = γ m t * J g := by
      have h := congrFun (congrFun (U.compactRestriction_value t ft) k) m
      have hint := ((hright t ht).2 ft g).2
      change γ m t * ((U.value t).1 ft).val g = (U.den t)⁻¹ * U.chartNumerator t (compactRestriction ft) k m at h
      rw [compactRestriction_changeExponents] at h
      rw [← h]
      exact congrArg (fun w : ℂ => γ m t * w) hint.symm
    calc G f m aa κ t = γ m t * χ aa t * ε t * (den t * p t * J κ) := by unfold G; rw [hred']; ring
      _ = den t * (p t * ε t) * (γ m t * J g) := by rw [hJ]; ring
      _ = α t * U.chartNumerator t (compactRestriction f) k m := by rw [← hchart]; unfold α; ring
  have hcoef : U.HasEntireCompactContinuationOn C α := by
    intro f k m
    obtain ⟨aa, u, κ, hκ, hg⟩ :=
      PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact
        ((permutedShape B blockSwap).leviEmbedding ℝ m * k.val)
    exact ⟨G f m aa κ, hGd f m aa κ, hGC f k m aa u κ hκ hg⟩
  obtain ⟨P, hP, hPden, hPcoef⟩ :=
    exists_normalizedPresentation_of_compactChartContinuation (blocks_parameters b c d hd) hU
      (fun i => (blocks_admissible b c d (blockSwap⁻¹ i)).2) (realPairEpsilon_differentiable a)
      hC hCne hdend hden₀ hcoef hα
  have hPregular : P.IsRegularAt s := by rwa [MeromorphicFamily.IsRegularAt, hPden]
  have hphase : phase ≠ 0 := by
    have hc : ((Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ.measure
        (volume : Measure ℝ)).ne'
    unfold phase haarPhase realCharacterSwapPhase
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ Complex.I_ne_zero))
      (mul_ne_zero hc (pow_ne_zero _ Complex.I_ne_zero))
  have hε : ε s ≠ 0 := (realParameterSystem.pairEpsilon
    (pars 0) ((pars 1).map realParameterSystem.dual) a (s 0 - s 1)).ne_zero
  refine ⟨P.value s, ⟨P, hP, hPregular, rfl⟩, (den s)⁻¹ * ε s * phase,
    mul_ne_zero (mul_ne_zero (inv_ne_zero hden₀) hε) hphase, ?_⟩
  intro f k
  let f₀ : inducedKFinite π 0 := changeExponents B π s 0 f
  have hf₀ : compactRestriction f₀ = compactRestriction f :=
    compactRestriction_changeExponents B π s 0 f
  have hround : changeExponents B π 0 s f₀ = f :=
    compactRestriction_injective (π := π) s
      ((compactRestriction_changeExponents B π 0 s f₀).trans hf₀)
  have hκ : (permutedShape B blockSwap).leviEmbedding ℝ 1 * k.val =
      Iwasawa.diagonalUnits (1 : Fin 3 → ℝˣ) * (1 : upperUnipotent 3 ℝ).val * k.val := by
    simp only [map_one, OneMemClass.coe_one, one_mul]
  have hcoeff := hPcoef f₀ k 1 (G f₀ 1 1 k.val) (hGd f₀ 1 1 k.val)
    (hGC f₀ k 1 1 1 k.val k.2 hκ) s
  rw [hf₀] at hcoeff
  have hval : (slice (permutedShape B blockSwap) (permutedParameter blockSwap s)
      ((P.value s).1 f).val k.val) 1 =
      (P.den s)⁻¹ * P.chartNumerator s (compactRestriction (π := π) (s := s) f) k 1 :=
    congrFun (congrFun (P.compactRestriction_value s f) k) 1
  have hvalG := hval.trans (congrArg (fun w : ℂ => (P.den s)⁻¹ * w) hcoeff)
  have hγ : γ 1 s = 1 := by simp only [γ, PrincipalSeries.inducingCharacter_one, inv_one]
  have hχ : χ 1 s = 1 :=
    principalSeriesCharacter_one' 3 (fun i => RealLeviSlices.realPositionCharacter_one _ i)
  have hz : z s = 0 := sub_self _
  simp only [slice, map_one, one_mul, PrincipalSeries.inducingCharacter_one, inv_one,
    G, hγ, hχ, hz, fs, hround, hPden] at hvalG
  exact hvalG.trans (by ring)

/-- The normalized exchange in either source order is holomorphic where the
shifted relative exponent has nonnegative real part. -/
theorem normalizedHolomorphicAt (hex : UnnormalizedPresentationExistenceFor ℝ) (a : ℝˣ)
    (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (hd : 0 < d.weight) (s : Fin 2 → ℂ)
    (hs : 0 ≤ (relativeExponent b c d + (s 0 - s 1)).re) :
    IsNormalizedHolomorphicAt realParameterSystem a blockSwap (blocks b c d) s := by
  obtain ⟨_, ⟨P, hP, hPs, _⟩, _⟩ := exists_value_with_compact_formula hex a b c d hd s hs
  exact ⟨P, hP, hPs⟩

/-- Existence of an injective regular normalized swap in the given mixed-size real pair. -/
def HasInjectiveMixedPairValue (a : ℝˣ) (b : Bool) (c : RealCharacterData)
    (d : ComplexCharacterData) (s : Fin 2 → ℂ) : Prop :=
  ∃ A : InducedMap (B := shape b) (B' := permutedShape (shape b) blockSwap)
      (blocks b c d) s (permutedBlocks (B := shape b) blockSwap (blocks b c d))
      (permutedParameter (B := shape b) blockSwap s),
    IsNormalizedValue (B := shape b) realParameterSystem a blockSwap (blocks b c d) s A ∧
      Function.Injective A.1

/-- At equal real parts of the moved central exponents, the normalized swap in
either source order has an injective regular value. -/
theorem exists_injective_value (hex : UnnormalizedPresentationExistenceFor ℝ) (a : ℝˣ)
    (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (hd : 0 < d.weight) (s : Fin 2 → ℂ)
    (hs : (relativeExponent b c d + (s 0 - s 1)).re = 0) :
    HasInjectiveMixedPairValue a b c d s := by
  let cs := movedChar b c s
  let ds := movedBlock b d s
  have hD : 0 < ds.weight.natAbs := by
    simpa [ds, movedBlock_weight] using Int.natAbs_pos.mpr hd.ne'
  have hcenter : (relativeExponent b cs ds).re = 0 := by
    simpa [cs, ds, moved_relative] using hs
  obtain ⟨A, hA, w, hw, hformula⟩ := exists_value_with_compact_formula hex a b c d hd s hs.ge
  obtain ⟨T, hT⟩ := exists_mixedPairGammaContinuation hD hcenter.ge
  have hden := (reducedDenominator_spec hD hcenter.ge).1
  refine ⟨A, hA, ?_⟩
  intro f g hfg
  let lift (v : inducedKFinite (blocks b c d) s) : KF 3 (source b cs ds) :=
    ⟨v.val, blocks_carrier b c d s ▸ v.2⟩
  have hTfg : T 0 (lift f) = T 0 (lift g) := by
    apply ext_of_eqOn
    intro k hk
    let k' : unitaryCompact ℝ 3 := ⟨k, hk⟩
    have hcoef := (hformula f k').symm.trans
      ((congrArg (fun v => v.val k) hfg).trans (hformula g k'))
    have hred : reducedNumerator b cs ds (lift f) k 0 =
        reducedNumerator b cs ds (lift g) k 0 := mul_left_cancel₀ hw hcoef
    rw [hT.reducedNumerator_eq hD hcenter.ge (lift f) k,
      hT.reducedNumerator_eq hD hcenter.ge (lift g) k] at hred
    exact mul_left_cancel₀ hden hred
  have hsource : lift f = lift g := hT.injective_at_wall hD hcenter hTfg
  exact Subtype.ext (congrArg (fun v : KF 3 (source b cs ds) => v.val) hsource)

end RealMixedPair
end Langlands.NormalizedIntertwining.Archimedean
