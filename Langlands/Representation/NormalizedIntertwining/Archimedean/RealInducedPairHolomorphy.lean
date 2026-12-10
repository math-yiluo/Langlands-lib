import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactChartContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardBlockModel
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairReducedIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence

/-! Closed-cone normalized holomorphy for the actual exchange of two real size-two
standard blocks. -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open LeviTensor RealCharacterInducedSwap RealInducedSwapGeneric RealInducedSwapInverse
open RealBlockMultiplier RealBlockMultiplierAnalytic
open RealInducedSwapLieLimit (moved moved_weight moved_exponent)
open GramFormula PrincipalSeries

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

local notation "B₂" => realInducedPairShape
local notation "σ₂" => realInducedPairSwap

private def pairData (d e : ComplexCharacterData) : Fin 2 → RealBlock :=
  ![.induced d, .induced e]

/-- The smooth singleton standard modules for the two induced real blocks. -/
def realInducedPairBlocks (d e : ComplexCharacterData) : Blocks ℝ B₂ :=
  realStandardSingletonBlocks B₂ (pairData d e)

private theorem pairBlocks_admissible (d e : ComplexCharacterData) (i : Fin 2) :
    ((realInducedPairBlocks d e) i).IsIrreducibleAdmissible := by
  fin_cases i
  · exact isIrreducibleAdmissible_realStandardBlock_singleton (.induced d)
  · exact isIrreducibleAdmissible_realStandardBlock_singleton (.induced e)

private theorem pairBlocks_parameters (d e : ComplexCharacterData)
    (hd : 0 < d.weight) (he : 0 < e.weight) :
    IsBlockParameters realParameterSystem (realInducedPairBlocks d e) (fun i => [pairData d e i]) := by
  intro i
  fin_cases i
  · exact isRealLanglandsParameter_realStandardBlock_singleton (.induced d) (by
      intro b hb
      cases hb
      exact hd)
  · exact isRealLanglandsParameter_realStandardBlock_singleton (.induced e) (by
      intro b hb
      cases hb
      exact he)

/-- The compact-finite two-block induction equals the `O(4)`-finite submodule of the
standard module of the two moved characters, as a submodule of scalar functions. -/
theorem realInducedPairBlocks_carrier (d e : ComplexCharacterData) (t : Fin 2 → ℂ) :
    inducedKFinite (realInducedPairBlocks d e) t =
      KF 4 (source (moved d (t 0)) (moved e (t 1))) := by
  rw [realInducedPairBlocks, inducedKFinite_realStandardSingletonBlocks (hx := fun i => by fin_cases i <;> rfl)]
  rfl

private theorem realInducedPair_inversions :
    permutationInversions (B₂).length σ₂ = {((0 : Fin 2), (1 : Fin 2))} :=
  permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)

private theorem isGenericParameter_of_im_ne {u : ℂ} (h : u.im ≠ 0) (ε : ℤ) :
    IsGenericParameter u ε := by
  constructor <;> intro r hr <;> apply h <;>
    rw [hr] <;> simp

private theorem genericShift_of_im_ne (d e : ComplexCharacterData) {z : ℂ}
    (h : (d.exponent - e.exponent + z).im ≠ 0) : IsGenericShift d e z := by
  unfold IsGenericShift
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply isGenericParameter_of_im_ne <;>
    simpa [chA_exponent, chB_exponent] using h

private theorem pair_coarseRatio_recenter (d e : ComplexCharacterData)
    (s t : Fin 2 → ℂ) :
    realInducedPairCoarseGammaRatio (moved d (s 0)) (moved e (s 1)) (t 0 - t 1 - (s 0 - s 1)) =
      realInducedPairCoarseGammaRatio d e (t 0 - t 1) := by
  have h : t 0 - t 1 - (s 0 - s 1) + ((d.exponent + s 0) - (e.exponent + s 1)) =
      t 0 - t 1 + (d.exponent - e.exponent) := by ring
  unfold realInducedPairCoarseGammaRatio
  change ((t 0 - t 1 - (s 0 - s 1) + ((d.exponent + s 0) - (e.exponent + s 1)) + _) / _) *
      ((t 0 - t 1 - (s 0 - s 1) + ((d.exponent + s 0) - (e.exponent + s 1)) + _) / _) = _
  rw [h]
  rfl

private theorem differentiable_pair_parameter_product {ι : Type} [DecidableEq ι] [Fintype ι]
    {f : ι → (Fin 2 → ℂ) → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun t => ∏ i, f i t) := by
  intro t
  exact (HasFDerivAt.finsetProd (g' := fun i => fderiv ℂ (f i) t)
    fun i _ => (hf i t).hasFDerivAt).differentiableAt

private theorem differentiated_pair_targetCharacter (d e : ComplexCharacterData)
    (aa : Fin 4 → ℝˣ) : Differentiable ℂ (fun t : Fin 2 → ℂ => principalSeriesCharacter ℝ 4
      (realPositionCharacter (expanded (moved e (t 1)) (moved d (t 0)))) aa) := by
  let x := pairData e d
  let B' := permutedShape B₂ σ₂
  have hx (i : Fin B'.length) : (x i).rank = B'.size i := by fin_cases i <;> rfl
  have hlist (t : Fin 2 → ℂ) :
      source (moved e (t 1)) (moved d (t 0)) = realTwistedList x (permutedParameter σ₂ t) := rfl
  unfold principalSeriesCharacter
  apply differentiable_pair_parameter_product
  intro i
  apply Differentiable.mul_const
  have he (t : Fin 2 → ℂ) := pos_expanded (moved e (t 1)) (moved d (t 0))
  let ia := B'.indexEquiv.symm i
  have hi : B'.indexEquiv ia = i := B'.indexEquiv.apply_symm_apply i
  have hc (t : Fin 2 → ℂ) := realPositionCharacter_twistedList x (permutedParameter σ₂ t)
    hx ia.1 ia.2 (aa i)
  rw [show (fun t : Fin 2 → ℂ => realPositionCharacter
      (expanded (moved e (t 1)) (moved d (t 0))) i (aa i)) =
    (fun t => realPositionCharacter [x ia.1] ia.2 (aa i) *
      ((‖(aa i : ℝ)‖ ^ Module.finrank ℝ ℝ : ℝ) : ℂ) ^ permutedParameter σ₂ t ia.1) from
    funext fun t => by
      rw [he t, hlist t]
      have h := hc t
      change realPositionCharacter (realTwistedList x (permutedParameter σ₂ t))
        (B'.indexEquiv ia).val (aa i) = _ at h
      rwa [hi] at h]
  have ha : ((‖(aa i : ℝ)‖ ^ Module.finrank ℝ ℝ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.mpr (aa i).ne_zero)
  exact Differentiable.const_mul ((differentiable_apply (σ₂⁻¹ ia.1)).const_cpow (.inl ha)) _

private theorem differentiable_pair_inducingCharacter
    (m : (permutedShape B₂ σ₂).Levi ℝ) :
    Differentiable ℂ (fun t : Fin 2 → ℂ =>
      (inducingCharacter (permutedShape B₂ σ₂) (permutedParameter σ₂ t) m)⁻¹) := by
  apply Differentiable.inv (h := fun t => inducingCharacter (permutedShape B₂ σ₂) (permutedParameter σ₂ t) m)
  · unfold inducingCharacter
    apply differentiable_pair_parameter_product
    intro j
    have h : Differentiable ℂ (fun t : Fin 2 → ℂ => permutedParameter σ₂ t j) :=
      differentiable_apply (σ₂⁻¹ j)
    exact (h.add_const _).const_cpow (.inl (Complex.ofReal_ne_zero.mpr
      (NNReal.coe_ne_zero.mpr (normalizedDeterminantAbs ℝ _ (m j)).ne_zero)))
  · exact fun t => inducingCharacter_ne_zero (permutedParameter σ₂ t) m

set_option maxHeartbeats 1300000 in
/-- On compact group points the value of the continued normalized swap is a
nonzero scalar times the reduced four-crossing numerator. -/
theorem realInducedPairBlocks_exists_value_with_compact_formula
    (hex : UnnormalizedPresentationExistenceFor ℝ) (a : ℝˣ) (d e : ComplexCharacterData)
    (hd : 0 < d.weight) (he : 0 < e.weight) (s : Fin 2 → ℂ)
    (hs : 0 ≤ (d.exponent - e.exponent + (s 0 - s 1)).re) :
    ∃ A : InducedMap (realInducedPairBlocks d e) s
        (permutedBlocks σ₂ (realInducedPairBlocks d e)) (permutedParameter σ₂ s),
      IsNormalizedValue realParameterSystem a σ₂ (realInducedPairBlocks d e) s A ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ (f : inducedKFinite (realInducedPairBlocks d e) s)
        (k : unitaryCompact ℝ 4),
        (A.1 f).val k.val = c * realInducedPairReducedNumerator (moved d (s 0)) (moved e (s 1))
          ⟨f.val, realInducedPairBlocks_carrier d e s ▸ f.2⟩ k.val 0 := by
  let π := realInducedPairBlocks d e
  let μ := realParameterSystem.selfDualMeasure a
  let D := moved d (s 0)
  let E := moved e (s 1)
  let z (t : Fin 2 → ℂ) := t 0 - t 1 - (s 0 - s 1)
  let ds (i : Fin 2) := [pairData d e i]
  let ε (t : Fin 2 → ℂ) : ℂ := realParameterSystem.pairEpsilon
    (ds 0) ((ds 1).map realParameterSystem.dual) a (t 0 - t 1)
  let den (t : Fin 2 → ℂ) := realInducedPairReducedDenominator D E (z t)
  let p (t : Fin 2 → ℂ) := realInducedPairCoarseGammaRatio D E (z t)
  have hD : 0 < D.weight.natAbs := by simpa [D] using Int.natAbs_pos.mpr hd.ne'
  have hE : 0 < E.weight.natAbs := by simpa [E] using Int.natAbs_pos.mpr he.ne'
  have hcenter : 0 ≤ (D.exponent - E.exponent).re := by
    simpa [D, E, add_sub_add_comm] using hs
  have hzd : Differentiable ℂ z := ((differentiable_apply 0).sub (differentiable_apply 1)).sub_const _
  have hεd : Differentiable ℂ ε := (realPairEpsilon_differentiable a _ _).comp
    ((differentiable_apply 0).sub (differentiable_apply 1))
  have hdend : Differentiable ℂ den := (realInducedPairReducedDenominator_differentiable D E).comp hzd
  have hden₀ : den s ≠ 0 := by
    simpa [den, z] using (realInducedPairReducedDenominator_spec hD hE hcenter).1
  obtain ⟨U, hU⟩ := hex μ 4 B₂ π (pairBlocks_admissible d e) σ₂
  obtain ⟨c, hc⟩ := id hU
  let c₀ : ℝ := max c (max (s 0 - s 1).re
    (((d.weight.natAbs : ℝ) + (e.weight.natAbs : ℝ)) / 2 - (d.exponent - e.exponent).re))
  let C : Set (Fin 2 → ℂ) := { t | c₀ < (t 0 - t 1).re ∧
    (d.exponent - e.exponent + (t 0 - t 1)).im ≠ 0 }
  have hdiff : Continuous (fun t : Fin 2 → ℂ => t 0 - t 1) :=
    (continuous_apply 0).sub (continuous_apply 1)
  have hC : IsOpen C := (isOpen_lt continuous_const (Complex.continuous_re.comp hdiff)).inter
    (isOpen_ne_fun (Complex.continuous_im.comp (hdiff.const_add _)) continuous_const)
  have hCne : C.Nonempty := by
    let t : Fin 2 → ℂ := ![((c₀ + 1 : ℝ) : ℂ) +
      ((1 - (d.exponent - e.exponent).im : ℝ) : ℂ) * Complex.I, 0]
    refine ⟨t, ?_, ?_⟩
    · simp [t, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have h : (d.exponent - e.exponent + (t 0 - t 1)).im = 1 := by
        simp [t, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h]
      norm_num
  have hright (t : Fin 2 → ℂ) (ht : t ∈ C) := hc t (by
    rw [realInducedPair_inversions]
    intro ij hij
    obtain rfl := Finset.mem_singleton.mp hij
    exact (le_max_left _ _).trans_lt ht.1)
  have hnorm (t : Fin 2 → ℂ) :
      normalizingNumerator realParameterSystem σ₂ ds t * (p t * ε t) =
        normalizingDenominator realParameterSystem σ₂ ds a t := by
    rw [normalizingNumerator, normalizingDenominator, realInducedPair_inversions,
      Finset.prod_singleton, Finset.prod_singleton]
    change (realPairLFactor [.induced d] [realParameterSystem.dual (.induced e)]).denominator
        (1 + t 0 - t 1) * (p t * ε t) =
      (realPairLFactor [.induced d] [realParameterSystem.dual (.induced e)]).denominator
        (t 0 - t 1) * ε t
    unfold p z D E
    rw [pair_coarseRatio_recenter, add_sub_assoc, ← mul_assoc, mul_comm
      ((realPairLFactor [.induced d] [realParameterSystem.dual (.induced e)]).denominator (1 + (t 0 - t 1))),
      realInducedPairCoarseGammaRatio_mul_shift]
  let b (t : Fin 2 → ℂ) := den t * (p t * ε t) * (U.den t)⁻¹
  have hb (t : Fin 2 → ℂ) (ht : t ∈ C) :
      (normalizingNumerator realParameterSystem σ₂ ds t * U.den t) * b t =
        den t * normalizingDenominator realParameterSystem σ₂ ds a t := by
    have htU : U.den t ≠ 0 := (hright t ht).1
    change (normalizingNumerator realParameterSystem σ₂ ds t * U.den t) * b t =
      den t * normalizingDenominator realParameterSystem σ₂ ds a t
    rw [← hnorm t]
    dsimp [b]
    field_simp [htU]
  let fs (f : inducedKFinite π 0) : KF 4 (source D E) :=
    let f₀ := changeExponents B₂ π 0 s f
    ⟨f₀.val, realInducedPairBlocks_carrier d e s ▸ f₀.2⟩
  let γ (m : (permutedShape B₂ σ₂).Levi ℝ) (t : Fin 2 → ℂ) :=
    (inducingCharacter (permutedShape B₂ σ₂) (permutedParameter σ₂ t) m)⁻¹
  let χ (aa : Fin 4 → ℝˣ) (t : Fin 2 → ℂ) := principalSeriesCharacter ℝ 4
    (realPositionCharacter (expanded (moved e (t 1)) (moved d (t 0)))) aa
  let HaarPhase := realInducedPairHaarPhase μ D E
  let G (f : inducedKFinite π 0) (m : (permutedShape B₂ σ₂).Levi ℝ) (aa : Fin 4 → ℝˣ)
      (κ : Langlands.GeneralLinear 4 ℝ) (t : Fin 2 → ℂ) :=
    γ m t * χ aa t * ε t * HaarPhase * realInducedPairReducedNumerator D E (fs f) κ (z t)
  have hGd (f : inducedKFinite π 0) (m : (permutedShape B₂ σ₂).Levi ℝ)
      (aa : Fin 4 → ℝˣ) (κ : Langlands.GeneralLinear 4 ℝ) :
      Differentiable ℂ (G f m aa κ) :=
    ((((differentiable_pair_inducingCharacter m).mul (differentiated_pair_targetCharacter d e aa)).mul
      hεd).mul_const HaarPhase).mul ((realInducedPairReducedNumerator_differentiable D E (fs f) κ).comp hzd)
  have hGC (f : inducedKFinite π 0) (k : unitaryCompact ℝ 4)
      (m : (permutedShape B₂ σ₂).Levi ℝ) (aa : Fin 4 → ℝˣ) (u : upperUnipotent 4 ℝ)
      (κ : Langlands.GeneralLinear 4 ℝ) (hκ : κ ∈ unitaryCompact ℝ 4)
      (hg : (permutedShape B₂ σ₂).leviEmbedding ℝ m * k.val =
        Iwasawa.diagonalUnits aa * u.val * κ) (t : Fin 2 → ℂ) (ht : t ∈ C) :
      G f m aa κ t = b t * U.chartNumerator t (compactRestriction f) k m := by
    let g := (permutedShape B₂ σ₂).leviEmbedding ℝ m * k.val
    change g = _ at hg
    let ft := changeExponents B₂ π 0 t f
    let f' : KF 4 (source (moved d (t 0)) (moved e (t 1))) :=
      ⟨ft.val, realInducedPairBlocks_carrier d e t ▸ ft.2⟩
    have hflat : Set.EqOn f'.val (fs f).val (unitaryCompact ℝ 4) := by
      intro j hj
      have hh := congrFun (congrFun (compactRestriction_changeExponents B₂ π 0 t f) ⟨j, hj⟩) 1
      have hh₀ := congrFun (congrFun (compactRestriction_changeExponents B₂ π 0 s f) ⟨j, hj⟩) 1
      simpa [f', fs, ft, compactRestriction, slice, PrincipalSeries.inducingCharacter_one]
        using hh.trans hh₀.symm
    have hconv : 0 < ((chB (moved d (t 0))).exponent - (chA (moved e (t 1))).exponent).re := by
      have h := (le_max_right (s 0 - s 1).re _).trans_lt ((le_max_right c _).trans_lt ht.1)
      simp only [chB_exponent, chA_exponent, moved_exponent, moved_weight, Complex.sub_re,
        Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re] at h ⊢
      linarith
    have hz : z t ≠ 0 := by
      intro hz₀
      have h := congrArg Complex.re hz₀
      have hslt := (le_max_left (s 0 - s 1).re _).trans_lt ((le_max_right c _).trans_lt ht.1)
      simp [z] at h
      simp only [Complex.sub_re] at hslt
      linarith
    have hgap : (moved d (t 0)).exponent - (moved e (t 1)).exponent = D.exponent - E.exponent + z t := by
      simp only [D, E, z, moved_exponent]
      ring
    have hgeneric : IsGenericShift D E (z t) := genericShift_of_im_ne D E (by
      rw [← hgap]
      have heq : d.exponent + t 0 - (e.exponent + t 1) = d.exponent - e.exponent + (t 0 - t 1) := by ring
      simpa only [moved_exponent, heq] using ht.2)
    let J (g' : Langlands.GeneralLinear 4 ℝ) :=
      ∫ x : InversionCoordinates B₂ σ₂ → ℝ,
        f'.val (inversionIntegralArgument (B := B₂) σ₂ x g') ∂(Measure.pi fun _ => μ.measure)
    have hJ : J g = χ aa t * J κ := by
      have hG := (rawMap (moved d (t 0)) (moved e (t 1)) f').2.1.1.2 aa u κ
      change (rawMap (moved d (t 0)) (moved e (t 1)) f').val _ = χ aa t * _ at hG
      unfold J
      rw [real_inducedPair_integral_eq_rawMap μ _ _ hconv f' g,
        real_inducedPair_integral_eq_rawMap μ _ _ hconv f' κ, hg, hG]
      ring
    have hred := real_inducedPair_reducedCoefficient_eq_integral μ hD hE hcenter
      (by rfl : (moved d (t 0)).weight = D.weight) (by rfl : (moved e (t 1)).weight = E.weight)
      hgap hconv hgeneric hz hflat κ hκ
    have hred' : den t * p t * J κ = HaarPhase * realInducedPairReducedNumerator D E (fs f) κ (z t) := hred
    have hchart : (U.den t)⁻¹ * U.chartNumerator t (compactRestriction f) k m = γ m t * J g := by
      have h := congrFun (congrFun (U.compactRestriction_value t ft) k) m
      have hint := ((hright t ht).2 ft g).2
      change γ m t * ((U.value t).1 ft).val g = (U.den t)⁻¹ * U.chartNumerator t (compactRestriction ft) k m at h
      rw [compactRestriction_changeExponents] at h
      rw [← h]
      exact congrArg (fun w : ℂ => γ m t * w) hint.symm
    calc G f m aa κ t = γ m t * χ aa t * ε t * (den t * p t * J κ) := by unfold G; rw [hred']; ring
      _ = den t * (p t * ε t) * (γ m t * J g) := by rw [hJ]; ring
      _ = b t * U.chartNumerator t (compactRestriction f) k m := by rw [← hchart]; unfold b; ring
  have hcoef : U.HasEntireCompactContinuationOn C b := by
    intro f k m
    obtain ⟨aa, u, κ, hκ, hg⟩ :=
      PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact
        ((permutedShape B₂ σ₂).leviEmbedding ℝ m * k.val)
    exact ⟨G f m aa κ, hGd f m aa κ, hGC f k m aa u κ hκ hg⟩
  obtain ⟨P, hP, hPden, hPcoef⟩ :=
    exists_normalizedPresentation_of_compactChartContinuation (pairBlocks_parameters d e hd he) hU
      (fun i => (pairBlocks_admissible d e (σ₂⁻¹ i)).2) (realPairEpsilon_differentiable a)
      hC hCne hdend hden₀ hcoef hb
  have hPregular : P.IsRegularAt s := by rwa [MeromorphicFamily.IsRegularAt, hPden]
  have hHaar : HaarPhase ≠ 0 := by
    have hc : ((Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ)) : ℂ) ≠ 0 := by
      exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ.measure
        (volume : Measure ℝ)).ne'
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    unfold HaarPhase realInducedPairHaarPhase realCharacterSwapPhase
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hI))
      (mul_ne_zero hc (pow_ne_zero _ hI))) (mul_ne_zero hc (pow_ne_zero _ hI)))
      (mul_ne_zero hc (pow_ne_zero _ hI))
  have hε : ε s ≠ 0 := (realParameterSystem.pairEpsilon
    (ds 0) ((ds 1).map realParameterSystem.dual) a (s 0 - s 1)).ne_zero
  refine ⟨P.value s, ⟨P, hP, hPregular, rfl⟩, (den s)⁻¹ * ε s * HaarPhase,
    mul_ne_zero (mul_ne_zero (inv_ne_zero hden₀) hε) hHaar, ?_⟩
  intro f k
  change inducedKFinite π s at f
  let f₀ : inducedKFinite π 0 := changeExponents B₂ π s 0 f
  have hf₀ : compactRestriction f₀ = compactRestriction f :=
    compactRestriction_changeExponents B₂ π s 0 f
  have hround : changeExponents B₂ π 0 s f₀ = f :=
    compactRestriction_injective (π := π) s
      ((compactRestriction_changeExponents B₂ π 0 s f₀).trans hf₀)
  have hκ : (permutedShape B₂ σ₂).leviEmbedding ℝ 1 * k.val =
      Iwasawa.diagonalUnits (1 : Fin 4 → ℝˣ) * (1 : upperUnipotent 4 ℝ).val * k.val := by
    simp only [map_one, OneMemClass.coe_one, one_mul]
  have hcoeff := hPcoef f₀ k 1 (G f₀ 1 1 k.val) (hGd f₀ 1 1 k.val)
    (hGC f₀ k 1 1 1 k.val k.2 hκ) s
  rw [hf₀] at hcoeff
  have hval : (slice (permutedShape B₂ σ₂) (permutedParameter σ₂ s)
      ((P.value s).1 f).val k.val) 1 =
      (P.den s)⁻¹ * P.chartNumerator s (compactRestriction (π := π) (s := s) f) k 1 :=
    congrFun (congrFun (P.compactRestriction_value s f) k) 1
  have hvalG := hval.trans (congrArg (fun w : ℂ => (P.den s)⁻¹ * w) hcoeff)
  have hγ : γ 1 s = 1 := by simp only [γ, PrincipalSeries.inducingCharacter_one, inv_one]
  have hχ : χ 1 s = 1 := by
    exact principalSeriesCharacter_one' 4 (fun i => RealLeviSlices.realPositionCharacter_one _ i)
  have hz : z s = 0 := sub_self _
  simp only [slice, map_one, one_mul, PrincipalSeries.inducingCharacter_one, inv_one,
    G, hγ, hχ, hz, fs, hround, hPden] at hvalG
  exact hvalG.trans (by ring)

/-- For the actual two-block standard model, the convergent integral yields a regular
normalized presentation at every point with nonnegative real relative exponent. -/
theorem realInducedPairBlocks_normalizedHolomorphicAt
    (hex : UnnormalizedPresentationExistenceFor ℝ) (a : ℝˣ) (d e : ComplexCharacterData)
    (hd : 0 < d.weight) (he : 0 < e.weight) (s : Fin 2 → ℂ)
    (hs : 0 ≤ (d.exponent - e.exponent + (s 0 - s 1)).re) :
    IsNormalizedHolomorphicAt realParameterSystem a σ₂ (realInducedPairBlocks d e) s := by
  obtain ⟨_, ⟨P, hP, hPs, _⟩, _⟩ :=
    realInducedPairBlocks_exists_value_with_compact_formula hex a d e hd he s hs
  exact ⟨P, hP, hPs⟩

end Langlands.NormalizedIntertwining.Archimedean
