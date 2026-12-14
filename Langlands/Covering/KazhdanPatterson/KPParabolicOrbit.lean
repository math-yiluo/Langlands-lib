import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicCartanVolume
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitalIntegral

/-! # A common parabolic Haar normalization across regular orbits -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory Set QuotientIntegration _root_.Topology HarmonicAnalysis.UnitConjugation
open HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open HarmonicAnalysis.LinearHaarScaling.Internal (absE absE_ne_zero absE_ne_top)
open scoped ENNReal

universe u v

private theorem kpClosedCentralizer {A : Type v} [Ring A] [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    (x : A) : IsClosed ((conjugationCentralizer x : Subgroup Aˣ) : Set Aˣ) := by
  have h : ((conjugationCentralizer x : Subgroup Aˣ) : Set Aˣ) =
      {g : Aˣ | (g : A) * x = x * (g : A)} :=
    Set.ext (mem_conjugationCentralizer_iff x)
  rw [h]
  exact isClosed_eq (Units.continuous_val.mul_const x) (continuous_const.mul Units.continuous_val)

variable (F : Type u) [NontriviallyNormedField F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [ProperSpace F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A] {e : A}
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [MeasurableSpace (Subalgebra.centralizer F ({e} : Set A))ˣ]
  [BorelSpace (Subalgebra.centralizer F ({e} : Set A))ˣ]

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

/-- The factorization identity with specified Haar measures and scalar, independent of
which regular orbit will be integrated. -/
def KPParabolicFactorization (he : IsIdempotentElem e) (K : OpenSubgroup Aˣ)
    (μG : Measure Aˣ) (μM : Measure Leviˣ) (μ₀ : Measure Upper) (c : ℝ≥0∞) : Prop :=
  (μM.prod (μ₀.prod (μG.comap (K.toSubgroup.subtype : K →* Aˣ)))).map
    (fun p : Leviˣ × (Upper × K) =>
      Units.map (Levi).val.toMonoidHom p.1 * (upperCornerUnit F he p.2.1 * p.2.2.val)) = c • μG

/-- For fixed Haar data the scalar on a regular Levi orbit is the common factorization
scalar times the modulus of the upper adjoint. -/
theorem kpMapParabolicOrbit (he : IsIdempotentElem e)
    (X : Levi) (hX : (X : A) ∈ regularSet F A) (K : OpenSubgroup Aˣ)
    (hK : IsCompact (K : Set Aˣ))
    [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
    [BorelSpace (LeftQuotient (conjugationCentralizer X))]
    [MeasurableSpace (LeftQuotient (conjugationCentralizer (X : A)))]
    [BorelSpace (LeftQuotient (conjugationCentralizer (X : A)))]
    (μG : Measure Aˣ) [μG.IsHaarMeasure] (μM : Measure Leviˣ) [μM.IsHaarMeasure]
    (μ₀ : Measure Upper) [μ₀.IsAddHaarMeasure] (c : ℝ≥0∞)
    (hc : KPParabolicFactorization F he K μG μM μ₀ c)
    (μH : Measure (conjugationCentralizer (X : A))) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (μJ : Measure (conjugationCentralizer X)) [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant]
    (hE : MeasurePreserving (conjugationCentralizerEquiv he X hX) μJ μH)
    (νG : Measure (LeftQuotient (conjugationCentralizer (X : A))))
    (νM : Measure (LeftQuotient (conjugationCentralizer X)))
    (hG : IsCompatible _ μG μH νG) (hM : IsCompatible _ μM μJ νM) :
    (νM.prod (μ₀.prod (μG.comap (K.toSubgroup.subtype : K →* Aˣ)))).map
      (parabolicOrbitalPoint F X K) = (upperAdjointModulus F X * c) •
        νG.map (orbitalPoint (X : A)) := by
  have : ProperSpace A := FiniteDimensional.proper F A
  have : ProperSpace Levi := FiniteDimensional.proper F Levi
  have : ProperSpace Upper := FiniteDimensional.proper F Upper
  have : SecondCountableTopology Aᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  have : SecondCountableTopology (leviUnits F (e := e)) :=
    (IsEmbedding.subtypeVal (p := fun g : Aˣ => g ∈ leviUnits F (e := e))).secondCountableTopology
  have : SecondCountableTopology Leviˣ :=
    (leviUnitsEquiv F (e := e)).toHomeomorph.isEmbedding.secondCountableTopology
  have : SecondCountableTopology K :=
    (IsEmbedding.subtypeVal (p := fun g : Aˣ => g ∈ K)).secondCountableTopology
  let μK := μG.comap (K.toSubgroup.subtype : K →* Aˣ)
  have : μK.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) (f := K.toSubgroup.subtype) μG
      K.isOpen.isOpenEmbedding_subtypeVal
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨ν, hν, hChange⟩ := idempotentParabolicOrbitChange F e he X hX μ₀
  have : ν.IsAddHaarMeasure := hν
  let H := conjugationCentralizer (X : A)
  let J := conjugationCentralizer X
  let j : Leviˣ →* Aˣ := Units.map (Levi).val.toMonoidHom
  let E := (conjugationCentralizerEquiv he X hX).toMulEquiv
  have heq (g : J) : (E g : Aˣ) = j (g : Leviˣ) := conjugationCentralizerEquiv_apply_val he X hX g
  have hH : IsClosed (H : Set Aˣ) := kpClosedCentralizer (X : A)
  have hJ : IsClosed (J : Set Leviˣ) := kpClosedCentralizer X
  let k (p : Upper × K) := upperCornerUnit F he p.1 * p.2.val
  have hk : Continuous k := by
    have hu : Continuous (upperCornerUnit F he) := Units.continuous_iff.mpr
      ⟨continuous_const.add continuous_subtype_val, continuous_const.sub continuous_subtype_val⟩
    exact (hu.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hj : Continuous j := continuous_subtype_val.units_map _
  obtain ⟨r, _, hr, _⟩ := exists_continuous_isNormalizingFunction H hH μH
  let Ψ := parabolicOrbitalQuotientPoint F he X hX K
  have hΨ : Measurable Ψ := (continuous_parabolicOrbitalQuotientPoint F he X hX K).measurable
  have hProd : (νM.prod (μ₀.prod μK)).map Ψ = c • νG :=
    hG.map_quotientFactorizationProduct H J j E heq k hH hJ hj hk hE hM
      (μ₀.prod μK) c hc _ hr
  let Φ := parabolicOrbitalPoint F X K
  let Ω := orbitalPoint (X : A)
  have hΩ : Measurable Ω := (continuous_orbitalPoint (X : A)).measurable
  have hΦ : Measurable Φ := (continuous_parabolicOrbitalPoint F X K).measurable
  have hΩΨ := congrArg (Measure.map Ω) hProd
  rw [Measure.map_map hΩ hΨ, Measure.map_smul _ hΩ.aemeasurable] at hΩΨ
  have hνeq : ν = (upperAdjointModulus F X)⁻¹ • μ₀ := by
    have h := (hChange 1).1
    simp only [inv_one, Units.val_one, one_mul, mul_one] at h
    exact h.symm.trans (map_upperCornerAdjoint_addHaar F he X hX μ₀)
  have hδ₀ : upperAdjointModulus F X ≠ 0 := absE_ne_zero (fun hh =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hh)
      (LinearMap.ker_eq_bot.mpr (upperCornerAdjoint_bijective_of_mem_regularSet F he X hX).injective))
  have hδTop : upperAdjointModulus F X ≠ ∞ := absE_ne_top _
  suffices hh : (νM.prod (ν.prod μK)).map Φ = (νM.prod (μ₀.prod μK)).map (Ω ∘ Ψ) by
    rw [hνeq, Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_smul _ hΦ.aemeasurable,
      hΩΨ] at hh
    rw [mul_smul, ← hh, smul_smul, ENNReal.mul_inv_cancel hδ₀ hδTop, one_smul]
  have hIntegral (f : A → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ a, f a ∂(νM.prod (ν.prod μK)).map Φ) =
      ∫⁻ a, f a ∂(νM.prod (μ₀.prod μK)).map (Ω ∘ Ψ) := by
    have hFiber (q : LeftQuotient J) :
        (∫⁻ p, f (Φ (q, p)) ∂ν.prod μK) = ∫⁻ p, f (Ω (Ψ (q, p))) ∂μ₀.prod μK := by
      let L := upperCornerAdjoint F (orbitalPoint X q)
      have hL : Measurable L := (LinearMap.toContinuousLinearMap L).continuous.measurable
      have hmap : μ₀.map L = ν := by
        induction q using Quotient.inductionOn with
        | h m => exact (hChange m).1
      have hF : Measurable fun p : Upper × K => f (Φ (q, p)) :=
        (hf.comp hΦ).comp (measurable_const.prodMk measurable_id)
      calc
        _ = ∫⁻ p, f (Φ (q, p)) ∂(μ₀.map L).prod (μK.map id) := by
          rw [hmap, Measure.map_id]
        _ = ∫⁻ p, f (Φ (q, L p.1, p.2)) ∂μ₀.prod μK := by
          rw [Measure.map_prod_map _ _ hL measurable_id]
          exact lintegral_map hF (hL.prodMap measurable_id)
        _ = _ := lintegral_congr fun p =>
          congrArg f (orbitalPoint_mul_coordinates F he X hX K q p).symm
    calc
      _ = ∫⁻ p, f (Φ p) ∂νM.prod (ν.prod μK) := lintegral_map hf hΦ
      _ = ∫⁻ q, ∫⁻ p, f (Φ (q, p)) ∂ν.prod μK ∂νM :=
        lintegral_prod _ (hf.comp hΦ).aemeasurable
      _ = ∫⁻ q, ∫⁻ p, f (Ω (Ψ (q, p))) ∂μ₀.prod μK ∂νM := lintegral_congr hFiber
      _ = ∫⁻ p, f ((Ω ∘ Ψ) p) ∂νM.prod (μ₀.prod μK) :=
        (lintegral_prod _ (hf.comp (hΩ.comp hΨ)).aemeasurable).symm
      _ = _ := (lintegral_map hf (hΩ.comp hΨ)).symm
  ext s hs
  simpa only [lintegral_indicator_one hs] using hIntegral (s.indicator 1)
    (measurable_one.indicator hs)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsModuleTopology F A] in
/-- The factorization scalar can be chosen before specifying the orbit. -/
theorem kpParabolicFactorization_exists (he : IsIdempotentElem e) (K : OpenSubgroup Aˣ)
    (hK : IsCompact (K : Set Aˣ))
    (hfac : ∀ g : Aˣ, ∃ p ∈ parabolicUnits F he, ∃ k ∈ K, g = p * k)
    (μG : Measure Aˣ) [μG.IsHaarMeasure] (μM : Measure Leviˣ) [μM.IsHaarMeasure]
    (μ₀ : Measure Upper) [μ₀.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ KPParabolicFactorization F he K μG μM μ₀ c := by
  have : ProperSpace A := FiniteDimensional.proper F A
  have : ProperSpace Levi := FiniteDimensional.proper F Levi
  have : ProperSpace Upper := FiniteDimensional.proper F Upper
  have : SecondCountableTopology Aᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  have : SecondCountableTopology (leviUnits F (e := e)) :=
    (IsEmbedding.subtypeVal (p := fun g : Aˣ => g ∈ leviUnits F (e := e))).secondCountableTopology
  have : SecondCountableTopology Leviˣ :=
    (leviUnitsEquiv F (e := e)).toHomeomorph.isEmbedding.secondCountableTopology
  exact idempotentParabolicHaarFactorization F he K hK hfac μG μM μ₀

end Langlands.KazhdanPatterson
