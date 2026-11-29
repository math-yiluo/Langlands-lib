import Langlands.Global.AdelicWeakConstantTermLeviSiegelBound
import Langlands.Global.AdelicNormOneSiegelDominatedIntegrabilityProof
import Langlands.Global.AdelicWeakConstantTermDirectness
import Langlands.Global.AdelicLocalL2DerivativeBoundProof
import Langlands.Global.AdelicSiegelRationalConjugateCountingProof

/-! # Weighted temperedness of weak constant terms on the Levi quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal BigOperators

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints AdelicSiegelFactors

/-- Squaring a Levi Siegel bound and dividing by the quotient-height weight gives the
inverse root-logarithmic power required for the chart integral. -/
private theorem weighted_square_le {u B δ σ τ r C₁ C₂ : ℝ} (e d₀ : ℕ)
    (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hσ : 1 ≤ σ) (hτ : 1 ≤ τ) (hr : 1 ≤ r)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hστ : σ ≤ C₁ * τ) (hrσ : r ≤ C₂ * σ)
    (hb : u ≤ B * Real.sqrt δ * σ ^ e) :
    (u / τ ^ (2 * e + d₀)) ^ 2 ≤
      (B ^ 2 * C₁ ^ (2 * e + d₀) * C₂ ^ d₀) * δ * r⁻¹ ^ d₀ := by
  have hsq : u ^ 2 ≤ B ^ 2 * (δ * σ ^ (2 * e)) := by
    calc
      u ^ 2 ≤ (B * Real.sqrt δ * σ ^ e) ^ 2 := pow_le_pow_left₀ hu hb 2
      _ = B ^ 2 * (δ * σ ^ (2 * e)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hδ, mul_comm 2 e, pow_mul]
        ring
  let w := (τ ^ (2 * e + d₀))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hτ) _)
  have hw₁ : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hτ)
  rw [div_eq_mul_inv, mul_pow]
  change u ^ 2 * w ^ 2 ≤ _
  calc
    u ^ 2 * w ^ 2 ≤ u ^ 2 * w :=
      mul_le_mul_of_nonneg_left (by rw [pow_two]; exact mul_le_of_le_one_right hw hw₁)
        (sq_nonneg _)
    _ ≤ (B ^ 2 * (δ * σ ^ (2 * e))) * w := mul_le_mul_of_nonneg_right hsq hw
    _ = B ^ 2 * (δ * σ ^ (2 * e) * w) := mul_assoc _ _ _
    _ ≤ B ^ 2 * (C₁ ^ (2 * e + d₀) * C₂ ^ d₀ * δ * r⁻¹ ^ d₀) :=
      mul_le_mul_of_nonneg_left
        (mul_pow_mul_inv_pow_le (2 * e) d₀ hδ hσ hτ hr hC₁ hC₂ hστ hrσ) (sq_nonneg _)
    _ = _ := by ring

/-- Weighted temperedness on `K × M(F) \ M(𝔸)¹`, using the norm-one chart for the Levi
Siegel setup of the standard parabolic family. -/
theorem weakConstantTermLeviTempered : WeakConstantTermLeviTemperedStatement := by
  intro F _ _ G _ _ _ hG K N d rho hsmooth hcalc hKmax hrho fam hK Φ hΦ J ψ hψ x hx
  have hM : IsConnectedReductive (fam.M J) := (fam.isCompatible J).levi.isConnectedReductive
  let μK := compactHaarProbability F G K hK.isCompact
  let μM := normOneRationalQuotientHaarMeasure F (fam.M J)
  let : IsFiniteMeasure μM :=
    isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F (fam.M J) hM
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsub : Subsingleton (AdelicGroupPoints F G) :=
      ⟨fun _ _ => (RepresentationGrowth.isClosedEmbedding_adelicMatrix F G rho hrho).injective
        (Units.ext (Matrix.ext fun i => Fin.elim0 i))⟩
    refine ⟨0, ?_⟩
    change MemLp _ 2 (μK.prod μM)
    have hconst : MemLp (fun _ => ψ 1) 2 (μK.prod μM) := memLp_const _
    refine MemLp.ae_eq (Eventually.of_forall fun _ => ?_) hconst
    simp only [pow_zero, div_one]
    exact congrArg ψ (hsub.elim _ _)
  -- Use the algebraic Siegel setup of the given family to choose the covering Levi chart.
  let leviMap := map F (fam.M J) G (fam.l J ≫ fam.p J)
  let rhoM := rho.restrict (fam.l J ≫ fam.p J)
  have hrhoM : IsClosedSubgroup rhoM := (fam.isClosedSubgroup_levi J).comp hrho
  obtain ⟨T₀M, jM, hsetupM⟩ := fam.exists_leviSiegelAlgebraicSetup J
  obtain ⟨C, t, W, d₀, L, hW, hW₁, hL, hintegral⟩ :=
    exists_normOneSiegelIntegralBound (fam.torus J) fam.ν jM hM hsetupM
  obtain ⟨C₁, hC₁, hheight⟩ :=
    exists_adelicLogHeight_le_mul_rationalLogHeight hM hsetupM rhoM hN C t hW
  obtain ⟨C₂, hC₂, hroot⟩ :=
    exists_siegelRootLogSize_le_mul_adelicLogHeight hsetupM rhoM hN hrhoM C t hW
  -- Chamber growth and the unitary exponent sum give one bound for all compact right factors.
  let y := map F (fam.P J) G (fam.p J) x
  let Ω : Set (AdelicGroupPoints F G) := (fun k => y * k) '' (K : Set (AdelicGroupPoints F G))
  have hΩ : IsCompact Ω := hK.isCompact.image (continuous_const.mul continuous_id)
  have hD : LogSquareIntegrableSiegelDerivativeBoundsStatement :=
    logSquareIntegrableSiegelDerivativeBounds_of_reduction adelicLocalL2DerivativeBound
      siegelRationalConjugateCounting
  obtain ⟨T₀G, jG, hsetupG⟩ := exists_isSiegelAlgebraicSetup hG fam.i fam.maximalSplit
    fam.ν fam.generic
  have hgrowth := fam.hasSiegelChamberGrowth_of_mem_splitComponentOrbitSpan jG rho hN J
    (adelicSiegelConstantTermGrowth hD F G fam T₀G jG hsetupG rho hN hrho K hKmax hK
      hsmooth hcalc Φ hΦ J)
    (StandardParabolicFamily.IsWeakConstantTerm.mem_splitComponentOrbitSpan fam hψ)
  have hψauto := hψ.isAutomorphicOn
  obtain ⟨s, c, hdec, hψeq⟩ := hψ
  classical
  let S := s.filter (fun lam => parameterRealPart F (fam.P J) lam = 0)
  have hsum : ψ = ∑ lam ∈ S, c lam := hψeq
  have hexp : ∀ lam ∈ S, fam.HasExponent J lam (c lam) :=
    fun lam h => hdec.exponent lam (Finset.mem_filter.mp h).1
  have hunit : ∀ lam ∈ S, parameterRealPart F (fam.P J) lam = 0 :=
    fun _ h => (Finset.mem_filter.mp h).2
  rw [hsum] at hgrowth
  obtain ⟨e, B, hbound⟩ := fam.exists_leviSiegelBound_of_chamberGrowth J rho
    standardNestedHalfModulusCompatibility hsetupG hN hrho S c hexp hunit hgrowth hsetupM
    C t hW.isCompact hΩ
  rw [← hsum] at hbound
  have hψc : Continuous ψ := hψauto.2.1.1
  have hinv (q : AdelicGroupPoints F (fam.M J)) (hq : q ∈ rationalSubgroup F (fam.M J))
      (m : AdelicGroupPoints F (fam.M J)) (w : AdelicGroupPoints F G) :
      ψ (leviMap (q * m) * w) = ψ (leviMap m * w) := by
    rcases hq with ⟨r, rfl⟩
    have hq' : leviMap (rational F (fam.M J) r) ∈
        parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J) :=
      Subgroup.mem_sup_right (MonoidHom.mem_range.mpr ⟨r, rfl⟩)
    rw [map_mul, mul_assoc, hψauto.1 _ hq']
  -- Descend the continuous numerator, and use the full quotient height on each Levi slice.
  let n := 2 * e + d₀
  let τ (m : AdelicGroupPoints F (fam.M J)) :=
    rationalLogHeight F (fam.M J) rhoM (LeftCosetSpace.mk (rationalSubgroup F (fam.M J)) m)
  let τ₁ (q : NormOneRationalQuotient F (fam.M J)) :=
    rationalLogHeight F (fam.M J) rhoM (normOneQuotientInclusion F (fam.M J) q)
  have hτm : Measurable τ :=
    (measurable_rationalLogHeight rhoM).comp (LeftCosetSpace.measurable_mk _)
  have hτ₁m : Measurable τ₁ := (measurable_rationalLogHeight rhoM).comp
    (continuous_normOneQuotientInclusion F (fam.M J)).measurable
  let u (z : K × normOneSubgroup F (fam.M J)) := ψ (leviMap z.2.val * (y * z.1.val))
  have huc : Continuous u :=
    hψc.comp ((leviMap.continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
  have hui : ∀ k, ∀ q ∈ rationalNormOneSubgroup F (fam.M J), ∀ m, u (k, q * m) = u (k, m) :=
    fun k q hq m => hinv q.val (rationalNormOneSubgroupInclusion F (fam.M J) ⟨q, hq⟩).property
      m.val (y * k.val)
  let g (z : K × NormOneRationalQuotient F (fam.M J)) :=
    u (z.1, z.2.out) / (τ₁ z.2 : ℂ) ^ n
  have hgm : AEStronglyMeasurable g (μK.prod μM) :=
    (InducedInnerProductSesquilinear.continuous_prod_out _ u huc hui).aestronglyMeasurable.div₀
      ((Complex.measurable_ofReal.comp (hτ₁m.comp measurable_snd)).pow_const n).aestronglyMeasurable
  -- Apply the same finite chart bound on every slice indexed by `K`.
  let D := B ^ 2 * C₁ ^ n * C₂ ^ d₀
  have hD₀ : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hC₁) _))
      (pow_nonneg (zero_le_one.trans hC₂) _)
  have hslice (k : K) :
      ∫⁻ q, ENNReal.ofReal (‖g (k, q)‖ ^ 2) ∂μM ≤ ENNReal.ofReal D * L := by
    let f (m : AdelicGroupPoints F (fam.M J)) :=
      ENNReal.ofReal ((‖ψ (leviMap m * (y * k.val))‖ / τ m ^ n) ^ 2)
    have hfm : Measurable f := ENNReal.measurable_ofReal.comp
      ((((hψc.comp (leviMap.continuous.mul_const (y * k.val))).measurable.norm).div
        (hτm.pow_const n)).pow_const 2)
    have hfi (q : AdelicGroupPoints F (fam.M J)) (hq : q ∈ rationalSubgroup F (fam.M J))
        (m : AdelicGroupPoints F (fam.M J)) : f (q * m) = f m := by
      have heq : τ (q * m) = τ m := congrArg (rationalLogHeight F (fam.M J) rhoM)
        (LeftCosetSpace.mk_subgroup_mul (rationalSubgroup F (fam.M J)) ⟨q, hq⟩ m)
      simp only [f, hinv q hq, heq]
    refine le_of_eq_of_le (lintegral_congr fun q => ?_)
      (hintegral f hfm hfi (ENNReal.ofReal D) ?_)
    · have hτ₁₀ : 0 ≤ τ₁ q := zero_le_one.trans (one_le_rationalLogHeight rhoM _)
      have hout : τ₁ q = τ q.out.val := congrArg (rationalLogHeight F (fam.M J) rhoM)
        (normOneQuotientInclusion_eq_mk_out q)
      simp only [g, u, f, norm_div, norm_pow, Complex.norm_real]
      rw [Real.norm_of_nonneg hτ₁₀, hout]
    · intro a ha v hv m hm k' hk' w hw
      let s := map F _ (fam.M J) (Standard.unipotentHom (fam.torus J) fam.ν ∅) v *
        map F _ (fam.M J) (Standard.leviHom (fam.torus J) fam.ν ∅) m *
        positiveMap F (fam.M J) fam.T (fam.torus J) T₀M jM a * k'
      have hs : s ∈ weakSiegelProduct F (fam.M J) fam.T (fam.torus J) fam.ν
          (canonicalStandardFactors F (fam.M J) fam.T (fam.torus J) fam.ν) C T₀M jM t :=
        (mem_productSet_iff F (fam.M J) fam.T (fam.torus J) fam.ν
          (canonicalStandardFactors F (fam.M J) fam.T (fam.torus J) fam.ν) C T₀M jM _ _).mpr
          ⟨v, hv, m, hm, a, ha, k', hk', rfl⟩
      have hnormOne : s * w ∈ normOneSubgroup F (fam.M J) :=
        (normOneSubgroup F (fam.M J)).mul_mem
          (hsetupM.weakSiegelProduct_subset_normOne F (fam.M J) fam.T (fam.torus J)
            fam.ν T₀M jM C t hs) (hW₁ hw)
      have hpt : IsSiegelPoint F (fam.M J) fam.T (fam.torus J) fam.ν T₀M jM C t W a (s * w) :=
        ⟨1, Subgroup.one_mem _, v, hv, m, hm, ha, k', hk', w, hw, by rw [one_mul]⟩
      have hb := hbound a (s * w) hpt hnormOne (y * k.val) ⟨k.val, k.property, rfl⟩
      let δ := siegelModulus F (fam.M J) fam.T (fam.torus J) fam.ν T₀M jM a
      have hδ : 0 ≤ δ := by
        dsimp only [δ]
        rw [← coe_siegelModulusNN]
        exact NNReal.coe_nonneg _
      have hsq := weighted_square_le e d₀ (norm_nonneg _) hδ
        (one_le_adelicLogHeight rhoM (s * w)) (one_le_rationalLogHeight rhoM _)
        (one_le_siegelRootLogSize (fam.torus J) fam.ν jM a) hC₁ hC₂
        (hheight s hs w hw) (hroot a ha v hv m hm k' hk' w hw) hb
      change f (s * w) ≤ _
      calc
        f (s * w) ≤ ENNReal.ofReal (D * δ * (siegelRootLogSize (fam.torus J) fam.ν jM a)⁻¹ ^ d₀) :=
          ENNReal.ofReal_le_ofReal hsq
        _ = _ := by
          rw [ENNReal.ofReal_mul (mul_nonneg hD₀ hδ), ENNReal.ofReal_mul hD₀]
          simp only [δ, ← coe_siegelModulusNN, ENNReal.ofReal_coe_nnreal]
  have hint : ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2) ∂(μK.prod μM) < ∞ := calc
    _ ≤ ∫⁻ k, ∫⁻ q, ENNReal.ofReal (‖g (k, q)‖ ^ 2) ∂μM ∂μK := lintegral_prod_le _
    _ ≤ ∫⁻ _k, ENNReal.ofReal D * L ∂μK := lintegral_mono hslice
    _ = ENNReal.ofReal D * L := by rw [lintegral_const, measure_univ, mul_one]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL
  have hLp : MemLp g 2 (μK.prod μM) := by
    rw [memLp_two_iff_integrable_sq_norm hgm]
    refine ⟨hgm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hint
  refine ⟨n, ?_⟩
  have hcomm (m : AdelicGroupPoints F (fam.M J)) : y * leviMap m = leviMap m * y :=
    (fam.commute_positiveSplitComponent_levi J ⟨x, hx⟩ m).eq
  change MemLp (fun z : K × NormOneRationalQuotient F (fam.M J) =>
    ψ (y * leviMap z.2.out.val * z.1.val) / (τ₁ z.2 : ℂ) ^ n) 2 (μK.prod μM)
  simpa only [g, u, hcomm, mul_assoc] using hLp

end Langlands.Global
