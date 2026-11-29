import Langlands.Global.AdelicWeakConstantTermChamberExtrapolation
import Langlands.Global.AdelicSiegelDominatedIntegrabilityProof
import Langlands.Global.AdelicFullRationalQuotientProduct
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicNormalizedLeviSliceL2
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Logarithmic weights and the split centre -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions

section Characters

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

/-- Rational translations preserve character logarithms, so the bound by logarithmic
height passes to the infimum over the rational class. -/
theorem exists_abs_characterLog_le_mul_rationalLogHeight {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hrho : IsClosedSubgroup rho)
    (χ : rationalCharacters G) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ y : RationalQuotient F G,
      |characterLog F G y.out χ| ≤ D * rationalLogHeight F G rho y := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (AdelicGroupPoints F G) :=
      ⟨fun _ _ => (RepresentationGrowth.isClosedEmbedding_adelicMatrix F G rho hrho).injective
        (Units.ext (Matrix.ext fun i => Fin.elim0 i))⟩
    refine ⟨1, le_rfl, fun y => ?_⟩
    rw [Subsingleton.elim y.out (1 : AdelicGroupPoints F G), characterLog_one]
    change |(0 : ℝ)| ≤ _
    simpa using (zero_le_one.trans (one_le_rationalLogHeight rho y))
  · obtain ⟨A, B, hA, hB, h⟩ := exists_abs_characterLog_le rho hN hrho χ
    let C := Real.log ((N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult))
    have hC : 0 ≤ C := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hN))
    let D := 1 + A + B * C + B
    have hD : 1 ≤ D := by dsimp [D]; nlinarith [mul_nonneg hB hC]
    have hDpos : 0 < D := zero_lt_one.trans_le hD
    have hσ (g : AdelicGroupPoints F G) :
        |characterLog F G g χ| ≤ D * adelicLogHeight F G rho g := by
      have hg := one_le_adelicLogHeight rho g
      calc
        _ ≤ A + B * (C + adelicLogHeight F G rho g) :=
          (h g).trans (add_le_add_right
            (mul_le_mul_of_nonneg_left (log_adelicHeight_le rho hN g) hB) _)
        _ ≤ _ := by
          have hconst : 0 ≤ 1 + A + B * C := by positivity
          dsimp [D]
          nlinarith [mul_nonneg hconst (sub_nonneg.mpr hg)]
    refine ⟨D, hD, fun y => ?_⟩
    let b := |characterLog F G y.out χ| / D - 1
    let S (q : rationalSubgroup F G) :=
      RepresentationGrowth.adelicSourceNorm F G rho ((q : AdelicGroupPoints F G) * y.out)
    have hbound (q : rationalSubgroup F G) : Real.exp b ≤ max 1 (S q) := by
      have hq := hσ ((q : AdelicGroupPoints F G) * y.out)
      rw [characterLog_mul,
        (characterLog_eq_zero_iff F G _).mpr (rationalSubgroup_le_normOneSubgroup F G q.property),
        zero_add] at hq
      have hlog : b ≤ Real.log (max 1 (S q)) := by
        have := (div_le_iff₀ hDpos).mpr (by simpa only [mul_comm D] using hq)
        change |characterLog F G y.out χ| / D ≤ 1 + Real.log (max 1 (S q)) at this
        linarith
      exact (Real.le_log_iff_exp_le (lt_max_of_lt_left one_pos)).mp hlog
    have hInf : Real.exp b ≤ max 1 (⨅ q, S q) := by
      by_cases hle : Real.exp b ≤ 1
      · exact hle.trans (le_max_left _ _)
      · exact (le_ciInf fun q => le_of_not_gt fun hq =>
          (not_lt_of_ge (hbound q)) (max_lt (lt_of_not_ge hle) hq)).trans (le_max_right _ _)
    have hlog := (Real.le_log_iff_exp_le (lt_max_of_lt_left one_pos)).mpr hInf
    have hquot : |characterLog F G y.out χ| / D ≤ rationalLogHeight F G rho y := by
      change _ ≤ 1 + Real.log (max 1 (⨅ q, S q))
      linarith
    simpa only [mul_comm D] using (div_le_iff₀ hDpos).mp hquot

end Characters

section SplitCentre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  {I : Type} [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral i)

omit [LocallyOfFiniteType G.X.hom] in
/-- On the product of the positive split centre with the norm-one quotient, the full quotient's
height controls the logarithmic norm of the central coordinate uniformly in the second factor. -/
theorem exists_one_add_norm_splitCentreLog_le_rationalLogHeight {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hrho : IsClosedSubgroup rho) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a : intrinsicSubgroup F T, ∀ y : NormOneRationalQuotient F G,
      1 + ‖(positiveLogCoordinateEquiv F T I e a).toAdd‖ ≤
        B * rationalLogHeight F G rho (rationalQuotientDecomposition F G T i hi I e hc (a, y)) := by
  classical
  have hχ (j : I) : ∃ χ : rationalCharacters G,
      characterRestrict i χ = (characterRestrict i).range.index • coordinateCharacter F I T e j :=
    (characterRestrict i).range.nsmul_index_mem (coordinateCharacter F I T e j)
  choose χ hχ using hχ
  choose D hD hbound using fun j => exists_abs_characterLog_le_mul_rationalLogHeight rho hrho (χ j)
  let B := ∑ j, D j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => zero_le_one.trans (hD j)
  refine ⟨1 + B, by linarith, fun a y => ?_⟩
  set q := rationalQuotientDecomposition F G T i hi I e hc (a, y)
  have hσ : 1 ≤ rationalLogHeight F G rho q := one_le_rationalLogHeight rho q
  have hcoord : ‖(positiveLogCoordinateEquiv F T I e a).toAdd‖ ≤
      B * rationalLogHeight F G rho q := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB (zero_le_one.trans hσ))).2 fun j => ?_
    have hlog : characterLog F G q.out (χ j) =
        characterLog F T.toGrp a.val (characterRestrict i (χ j)) := by
      have hq : q = LeftCosetSpace.mk (rationalSubgroup F G)
          (positivePointMap F G T i a * (y.out : normOneSubgroup F G)) := by
        have hy : LeftCosetSpace.mk (rationalNormOneSubgroup F G) y.out = y :=
          Quotient.out_eq y
        dsimp [q]
        conv_lhs => rw [← hy]
        exact rationalQuotientDecomposition_mk F G T i hi I e hc a y.out
      obtain ⟨g, hg, hout⟩ := out_mk_eq_rational_mul (F := F) (G := G)
        (positivePointMap F G T i a * (y.out : normOneSubgroup F G))
      rw [hq, hout, characterLog_mul,
        (characterLog_eq_zero_iff F G _).mpr (rationalSubgroup_le_normOneSubgroup F G hg), zero_add,
        characterLog_mul, (characterLog_eq_zero_iff F G _).mpr y.out.property, add_zero]
      exact DFunLike.congr_fun (characterLog_map F T.toGrp G i a.val) (χ j)
    let b := (positiveLogCoordinateEquiv F T I e a).toAdd j
    let ℓ : rationalCharacters T.toGrp →+ ℝ := characterLog F T.toGrp a.val
    have hb : b = ℓ (coordinateCharacter F I T e j) := rfl
    have hi1 : (1 : ℝ) ≤ (characterRestrict i).range.index := by
      exact_mod_cast Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero
        (H := (characterRestrict i).range))
    change characterLog F G q.out (χ j) = ℓ (characterRestrict i (χ j)) at hlog
    rw [hχ, map_nsmul, nsmul_eq_mul, ← hb] at hlog
    change ‖b‖ ≤ B * rationalLogHeight F G rho q
    rw [Real.norm_eq_abs]
    calc
      |b| ≤ ((characterRestrict i).range.index : ℝ) * |b| := le_mul_of_one_le_left (abs_nonneg b) hi1
      _ = |characterLog F G q.out (χ j)| := by
        rw [hlog, abs_mul, abs_of_nonneg (zero_le_one.trans hi1)]
      _ ≤ D j * rationalLogHeight F G rho q := hbound j q
      _ ≤ B * rationalLogHeight F G rho q := by
        apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hσ)
        exact Finset.single_le_sum (fun j _ => zero_le_one.trans (hD j)) (Finset.mem_univ j)
  change _ ≤ (1 + B) * rationalLogHeight F G rho q
  rw [add_mul, one_mul]
  exact add_le_add hσ hcoord

end SplitCentre

section WeightedL2

open RestrictionSplitCentre

private theorem integrable_inverse_splitLogPower {F : Type} [Field F] [NumberField F]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type} [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    {mu : Measure (intrinsicSubgroup F T)} (hmu : mu.IsHaarMeasure) {k : ℕ}
    (hk : Fintype.card I < k) :
    Integrable (fun a => ((1 + ‖(positiveLogCoordinateEquiv F T I e a).toAdd‖) ^ k)⁻¹) mu := by
  let : IsTopologicalGroup (intrinsicSubgroup F T) := positiveIsTopologicalGroup F T I e
  let : mu.IsHaarMeasure := hmu
  let L := positiveLogCoordinateEquiv F T I e
  let tag : Multiplicative (I → ℝ) ≃ₜ (I → ℝ) := Homeomorph.refl _
  let μM := Measure.map L mu
  let μR := Measure.map tag μM
  let : μM.IsHaarMeasure := L.isHaarMeasure_map mu
  let : μR.IsAddHaarMeasure :=
    { toIsAddLeftInvariant := ⟨by
        intro g
        have hm : Measurable (fun x : Multiplicative (I → ℝ) => Multiplicative.ofAdd g * x) :=
          (continuous_const.mul continuous_id).measurable
        have ha : Measurable (fun x : I → ℝ => g + x) :=
          (continuous_const.add continuous_id).measurable
        change Measure.map (g + ·) (Measure.map tag μM) = _
        rw [Measure.map_map ha tag.continuous.measurable]
        change Measure.map (tag ∘ (Multiplicative.ofAdd g * ·)) μM = _
        rw [← Measure.map_map tag.continuous.measurable hm,
          Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
      toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map μM tag
      toIsOpenPosMeasure := tag.continuous.isOpenPosMeasure_map tag.surjective }
  have htag : MeasurePreserving tag μM μR := ⟨tag.continuous.measurable, rfl⟩
  have hL : MeasurePreserving L mu μM := ⟨L.continuous.measurable, rfl⟩
  have hdim : (Module.finrank ℝ (I → ℝ) : ℝ) < (k : ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact_mod_cast hk
  have hR : Integrable (fun x : I → ℝ => ((1 + ‖x‖) ^ k)⁻¹) μR := by
    convert integrable_one_add_norm («μ» := μR) hdim using 1
    ext x
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  exact (htag.comp hL).integrable_comp_of_integrable hR

/-- A function descending to the canonical quotient and belonging to `L²` there is in
logarithmically weighted `L²` on the full rational quotient. -/
def CanonicalL2LogWeightStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∀ {N : ℕ} (rho : MatrixRepresentation G (Fin N)), IsClosedSubgroup rho →
      ∀ {Φ : AdelicGroupPoints F G → ℂ}, Measurable Φ →
        (∀ a ∈ canonicalRationalSubgroup F G, ∀ g, Φ (a * g) = Φ g) →
        MemLp (fun y : CanonicalQuotient F G => Φ y.out) 2 (canonicalMeasure F G) →
        ∃ m : ℕ, MemLp (fun y : RationalQuotient F G =>
          Φ y.out / (rationalLogHeight F G rho y : ℂ) ^ m) 2 (rationalQuotientHaarMeasure F G)

theorem canonicalL2LogWeight : CanonicalL2LogWeightStatement := by
  intro F _ _ G _ _ hG N rho hrho Φ hΦ hInv hLp
  classical
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have hT := (isSplitComponent_canonicalComponent F G).isCentralSplitTorus
  obtain ⟨I, _, ⟨e⟩⟩ := hT.isSplitSubtorus.1
  let : Fintype I := Fintype.ofFinite I
  let := canonical_finiteIndex F G hG
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let Q := rationalQuotientDecomposition F G T i hi I e hT.isCentral
  let μA := normalizedPositiveHaarMeasure F G T i hi I e hT.isCentral
  let μY := normOneRationalQuotientHaarMeasure F G
  have hQ : MeasurePreserving Q (μA.prod μY) (rationalQuotientHaarMeasure F G) :=
    measurePreserving_rationalQuotientDecomposition F G T i hi I e hT.isCentral
  have hLeft : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ∀ g, Φ (a * g) = Φ g :=
    fun a ha => hInv a (Subgroup.mem_sup_right ha)
  have hCentre (a : intrinsicSubgroup F T) (g : AdelicGroupPoints F G) :
      Φ (positivePointMap F G T i a * g) = Φ g := by
    apply hInv
    apply Subgroup.mem_sup_left
    change positivePointMap F G T i a ∈ canonicalSubgroup F G
    rw [canonicalSubgroup_eq_imageSubgroup]
    exact ⟨a.val, a.property, rfl⟩
  have hY (y : NormOneRationalQuotient F G) :
      Φ (canonicalNormOneQuotientHomeomorph F G hG y).out = Φ y.out := by
    have hy : LeftCosetSpace.mk (rationalNormOneSubgroup F G) y.out = y := Quotient.out_eq y
    conv_lhs => rw [← hy]
    rw [coe_canonicalNormOneQuotientHomeomorph, normOneToQuotient_mk]
    exact LeftCosetSpace.out_mk_of_invariant _ Φ hInv _
  have hLpY : MemLp (fun y : NormOneRationalQuotient F G => Φ y.out) 2 μY :=
    (memLp_congr_ae (Filter.Eventually.of_forall hY)).mp
      (hLp.comp_measurePreserving (measurePreserving_canonicalNormOneQuotientHomeomorph F G hG))
  have hSqY := (memLp_two_iff_integrable_sq_norm hLpY.aestronglyMeasurable).mp hLpY
  obtain ⟨B, _, hbound⟩ := exists_one_add_norm_splitCentreLog_le_rationalLogHeight
    hi e hT.isCentral rho hrho
  let m := Fintype.card I + 1
  let w (a : intrinsicSubgroup F T) := ((1 + ‖(positiveLogCoordinateEquiv F T I e a).toAdd‖) ^
    (2 * m))⁻¹
  have hw : Integrable w μA := integrable_inverse_splitLogPower e
    (normalizedPositiveHaarMeasure_isHaarMeasure F G T i hi I e hT.isCentral) (by dsimp [m]; omega)
  let f (y : RationalQuotient F G) := Φ y.out / (rationalLogHeight F G rho y : ℂ) ^ m
  have hf : Measurable f :=
    (LeftCosetSpace.measurable_out_of_invariant _ hΦ hLeft).div
      ((Complex.measurable_ofReal.comp (measurable_rationalLogHeight rho)).pow_const m)
  have hfSq : Measurable (fun y => ‖f y‖ ^ 2) := hf.norm.pow_const 2
  refine ⟨m, (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    ((hQ.integrable_comp hfSq.aestronglyMeasurable).mp ?_)⟩
  refine ((hw.const_mul (B ^ (2 * m))).mul_prod hSqY).mono'
    (hfSq.comp hQ.measurable).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  rintro ⟨a, y⟩
  have hq : Q (a, y) = LeftCosetSpace.mk (AdelicGroupPoints.rationalSubgroup F G)
      (positivePointMap F G T i a * (y.out : normOneSubgroup F G)) := by
    have hy : LeftCosetSpace.mk (rationalNormOneSubgroup F G) y.out = y := Quotient.out_eq y
    conv_lhs => rw [← hy]
    exact rationalQuotientDecomposition_mk F G T i hi I e hT.isCentral a y.out
  have heval : Φ (Q (a, y)).out = Φ y.out := by
    rw [hq, LeftCosetSpace.out_mk_of_invariant _ Φ hLeft, hCentre]
  let σ := rationalLogHeight F G rho (Q (a, y))
  have hσ : 0 < σ := zero_lt_one.trans_le (one_le_rationalLogHeight rho (Q (a, y)))
  have hratio : (σ ^ (2 * m))⁻¹ ≤ B ^ (2 * m) * w a := by
    dsimp only [w]
    rw [← div_eq_mul_inv, inv_eq_one_div]
    apply (div_le_div_iff₀ (pow_pos hσ _) (pow_pos (by positivity) _)).mpr
    simpa only [one_mul, mul_pow] using
      pow_le_pow_left₀ (by positivity) (hbound a y) (2 * m)
  change ‖(‖f (Q (a, y))‖ ^ 2 : ℝ)‖ ≤ B ^ (2 * m) * w a * ‖Φ y.out‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖Φ (Q (a, y)).out / (σ : ℂ) ^ m‖ ^ 2 ≤ _
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ.le, heval,
    div_pow, ← pow_mul, Nat.mul_comm m 2, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hratio (sq_nonneg _)).trans_eq (mul_comm _ _)

end WeightedL2

section Levi

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {K : Subgroup (AdelicGroupPoints F G)}
  {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth}
  {p : P ⟶ G} {iU : U ⟶ P} {l : M ⟶ P} {φ : AdelicGroupPoints F G → ℂ}

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every normalized Levi slice of a square-integrable inducing form belongs to weighted `L²`
on the full rational Levi quotient for any closed matrix embedding of the Levi. -/
theorem exists_memLp_logWeight_normalizedLeviSlice (hmax : IsMaximalCompactSubgroup F G K)
    (hM : IsConnectedReductive M)
    (hφ : IsSquareIntegrableInducedForm K hmax.1 rho hsmooth hcalc p iU l φ) (k : K)
    {n : ℕ} (rhoM : MatrixRepresentation M (Fin n)) (hrhoM : IsClosedSubgroup rhoM) :
    ∃ m : ℕ, MemLp (fun y : RationalQuotient F M =>
      normalizedLeviValue p l φ y.out k.val / (rationalLogHeight F M rhoM y : ℂ) ^ m)
      2 (rationalQuotientHaarMeasure F M) := by
  have hcont : Continuous (fun z : AdelicGroupPoints F M × AdelicGroupPoints F G =>
      normalizedLeviValue p l φ z.1 z.2) :=
    continuous_normalizedLeviValue p l (φ := φ) hφ.1.2.1.1
  have hk : Continuous (fun x : AdelicGroupPoints F M => (x, k.val)) :=
    continuous_id.prodMk continuous_const
  exact canonicalL2LogWeight F M hM rhoM hrhoM (hcont.comp hk).measurable
    (normalizedLeviValue_invariant p l hφ.1.1 hφ.2.1 k.val)
    (memLp_normalizedLeviValue_slice hmax hM hφ k)

end Levi

end Langlands.Global
