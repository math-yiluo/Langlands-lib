import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupParabolicMeasureDecomposition
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicOrbitalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # The finite parabolic constant-term formula for subgroup orbital integrals -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

open Function MeasureTheory QuotientIntegration Set
open scoped BigOperators ENNReal

universe u v

variable (F : Type u) [NontriviallyNormedField F] {A : Type v} [NormedRing A]
  [NormedAlgebra F A] {e : A}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

private theorem orbitalPoint_rightTranslate (X : Levi) (m : Leviˣ)
    (q : LeftQuotient (conjugationCentralizer X)) :
    orbitalPoint X (rightTranslate (conjugationCentralizer X) m q) =
      (conjugationHomeomorph m).symm (orbitalPoint X q) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  change orbitalPoint X (leftQuotientMap (conjugationCentralizer X) (a * m)) =
    (conjugationHomeomorph m).symm
      (orbitalPoint X (leftQuotientMap (conjugationCentralizer X) a))
  simp only [orbitalPoint_mk, conjugationHomeomorph_symm_apply, mul_inv_rev, Units.val_mul,
    mul_assoc]

variable [IsModuleTopology F A] [FiniteDimensional F A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- In a translated product cell, first conjugate the ambient test by the compact
representative, take the averaged constant term, and conjugate by the Levi representative. -/
def subgroupParabolicTest (he : IsIdempotentElem e) (K₀ : OpenSubgroup Aˣ)
    (hK₀ : IsCompact (K₀ : Set Aˣ)) (μ₀ : Measure K₀) [IsFiniteMeasureOnCompacts μ₀]
    (ν : Measure Upper) [IsFiniteMeasureOnCompacts ν] (m : Leviˣ) (k : Aˣ)
    (f : SchwartzBruhat A) : SchwartzBruhat Levi :=
  Hecke.TestFunction.pullback (conjugationHomeomorph m).symm
    (parabolicConstantTerm F he ν (compactConjugationAverage (K₀ : Set Aˣ) hK₀ μ₀
      (Hecke.TestFunction.pullback (conjugationHomeomorph k).symm f)))

variable (he : IsIdempotentElem e) (X : Subalgebra.centralizer F ({e} : Set A))
  (K : OpenSubgroup Aˣ) (Γ : Subgroup Aˣ) (hΓ : IsOpen (Γ : Set Aˣ))
  [SecondCountableTopology A] [SecondCountableTopology Aˣ]
  [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
  [BorelSpace (LeftQuotient (conjugationCentralizer X))]
  [MeasurableSpace (LeftQuotient (conjugationCentralizer (X : A)))]
  [BorelSpace (LeftQuotient (conjugationCentralizer (X : A)))]

local notation "J" => conjugationCentralizer X
local notation "Q" => LeftQuotient J
local notation "H" => conjugationCentralizer (X : A)
local notation "QG" => LeftQuotient H
local notation "L" => parabolicLeviSubgroup F X Γ
local notation "K₀" => parabolicCompactOpenSubgroup (X : A) K Γ hΓ

/-- A subgroup orbital integral is a finite sum of Levi subgroup orbital
integrals of the translated averaged constant terms. -/
def SubgroupParabolicOrbitalIntegralStatement (hK : IsCompact (K : Set Aˣ))
    (νG : Measure QG) (νM : Measure Q) (ν : Measure Upper) [IsFiniteMeasureOnCompacts ν]
    (μG : Measure Aˣ) [μG.IsHaarMeasure] (c : ℝ≥0∞)
    (hνG : OrbitalIntegralConverges (X : A) νG) (hνM : OrbitalIntegralConverges X νM) : Prop :=
  have := ‹FiniteDimensional F A›;
  have := ‹SecondCountableTopology A›;
  have := ‹SecondCountableTopology Aˣ›;
  have := ‹BorelSpace (LeftQuotient (conjugationCentralizer X))›;
  have := ‹BorelSpace (LeftQuotient (conjugationCentralizer (X : A)))›;
  let μ₀ := μG.comap (Subtype.val : K₀ → Aˣ)
  let : μ₀.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
    (f := (K₀).toSubgroup.subtype) μG (K₀).isOpen.isOpenEmbedding_subtypeVal
  let hK₀ := isCompact_parabolicCompactOpenSubgroup (X : A) K Γ hΓ hK
  ∃ (ι : Type v) (I : Fintype ι) (k : ι → K) (m : ι → Leviˣ),
    letI := I
    ∀ f : SchwartzBruhat A,
      c.toReal • subgroupOrbitalDistribution (X : A) Γ νG hνG f =
      ∑ i, subgroupOrbitalDistribution X L νM hνM
        (subgroupParabolicTest F he K₀ hK₀ μ₀ ν (m i) (k i).val f)

theorem subgroupParabolicOrbitalIntegral [CharZero F] (hX : (X : A) ∈ regularSet F A)
    (hK : IsCompact (K : Set Aˣ)) (hcomm : commutator Aˣ ≤ Γ) (hfin : Γ.FiniteIndex)
    (νG : Measure QG) (νM : Measure Q) [SFinite νM]
    (hνinv : ∀ m : Leviˣ, MeasurePreserving (rightTranslate J m) νM νM)
    (ν : Measure Upper) [ν.IsAddHaarMeasure] [SFinite ν]
    (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hΩ : Topology.IsClosedEmbedding (orbitalPoint (X : A)))
    (hmap : (νM.prod (ν.prod (μG.comap (Subtype.val : K → Aˣ)))).map
      (parabolicOrbitalPoint F X K) = c • νG.map (orbitalPoint (X : A)))
    (hνG : OrbitalIntegralConverges (X : A) νG) (hνM : OrbitalIntegralConverges X νM) :
    SubgroupParabolicOrbitalIntegralStatement F he X K Γ hΓ hK νG νM ν μG c hνG hνM := by
  classical
  let μ₀ := μG.comap (Subtype.val : K₀ → Aˣ)
  let : μ₀.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
    (f := (K₀).toSubgroup.subtype) μG (K₀).isOpen.isOpenEmbedding_subtypeVal
  let hK₀ := isCompact_parabolicCompactOpenSubgroup (X : A) K Γ hΓ hK
  let : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
  let : IsFiniteMeasure μ₀ := ⟨isCompact_univ.measure_lt_top⟩
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  let : SecondCountableTopology K :=
    (Topology.IsEmbedding.subtypeVal (p := fun g : Aˣ => g ∈ K)).secondCountableTopology
  let : SecondCountableTopology Upper :=
    (Topology.IsEmbedding.subtypeVal (p := fun a : A => a ∈ offDiagonalCorner F e)).secondCountableTopology
  let μK := μG.comap (Subtype.val : K → Aˣ)
  let Φ := parabolicOrbitalPoint F X K
  let νG' := νG.restrict (subgroupOrbitCell H Γ)
  let νM' := νM.restrict (subgroupOrbitCell J L)
  have hΦ : Measurable Φ := (continuous_parabolicOrbitalPoint F X K).measurable
  have hΩm : Measurable (orbitalPoint (X : A)) := hΩ.continuous.measurable
  obtain ⟨ι, k, m, hι, hsplit⟩ :=
    subgroupParabolicMeasureDecomposition F he X hX K Γ hΓ hK νM ν μG hνinv hcomm hfin
  let : Fintype ι := Fintype.ofFinite ι
  let μP := νM'.prod (ν.prod μ₀)
  let τ (i : ι) := parabolicMeasureCellTranslate F X K Γ hΓ (m i) (k i)
  let σ (i : ι) := μP.map (τ i)
  have hτ (i : ι) : Measurable (τ i) := by
    have hinc : Continuous (fun t : K₀ => (⟨t.val, t.property.1⟩ : K)) :=
      continuous_subtype_val.subtype_mk _
    have hk : Measurable (parabolicCompactRightTranslate (X : A) K Γ hΓ (k i)) :=
      ((continuous_mul_const (k i)).comp hinc).measurable
    exact ((hνinv (m i)).measurable.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (hk.comp (measurable_snd.comp measurable_snd)))
  have hsum : (Measure.sum σ).map Φ = c • νG'.map (orbitalPoint (X : A)) := by
    have h := map_parabolicOrbitalPoint_restrict_subgroup F he X hX K Γ νM ν μK νG c
      hΓ hcomm hΩ hΦ hmap
    rw [hsplit] at h
    exact h
  refine ⟨ι, inferInstance, k, m, fun f => ?_⟩
  have hF : Integrable (f : A → ℂ) (νG'.map (orbitalPoint (X : A))) := by
    apply (integrable_map_measure f.continuous.aestronglyMeasurable hΩm.aemeasurable).2
    rw [← orbitalIntegrand_eq_comp_orbitalPoint]
    exact (hνG f).restrict
  have hComp : Integrable (fun p => f (Φ p)) (Measure.sum σ) := by
    apply Integrable.comp_measurable _ hΦ
    rw [hsum]
    exact hF.smul_measure hc
  have hTerm (i : ι) : Integrable (fun p => f (Φ (τ i p))) μP :=
    (hComp.mono_measure (Measure.le_sum σ i)).comp_measurable (hτ i)
  calc
    _ = ∫ a, f a ∂(Measure.sum σ).map Φ := by
      rw [hsum, integral_smul_measure,
        integral_map hΩm.aemeasurable f.continuous.aestronglyMeasurable,
        subgroupOrbitalDistribution_apply, orbitalIntegrand_eq_comp_orbitalPoint]
      rfl
    _ = ∑ i, ∫ p, f (Φ p) ∂σ i := by
      rw [integral_map hΦ.aemeasurable f.continuous.aestronglyMeasurable,
        integral_sum_measure hComp, tsum_fintype]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show σ i = μP.map (τ i) from rfl,
        integral_map (f := fun p => f (Φ p)) (hτ i).aemeasurable
          (f.continuous.measurable.comp hΦ).aestronglyMeasurable,
        subgroupOrbitalDistribution_apply, orbitalIntegrand_eq_comp_orbitalPoint,
        integral_prod _ (hTerm i)]
      apply integral_congr_ae
      filter_upwards [(hTerm i).prod_right_ae] with q hq
      rw [Function.comp_apply, integral_prod _ hq, subgroupParabolicTest,
        Hecke.TestFunction.pullback_apply, parabolicConstantTerm_apply]
      apply integral_congr_ae
      filter_upwards [] with z
      rw [compactConjugationAverage_apply]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [Hecke.TestFunction.pullback_apply]
      apply congrArg f
      simp only [Φ, τ, parabolicMeasureCellTranslate, parabolicOrbitalPoint,
        parabolicCompactRightTranslate, conjugationHomeomorph_symm_apply]
      rw [orbitalPoint_rightTranslate F X (m i) q, conjugationHomeomorph_symm_apply]
      change ((↑(((t.val * (k i).val)⁻¹ : Aˣ))) : A) * _ * ↑(t.val * (k i).val) =
        (↑((k i).val⁻¹) : A) * (_ * _ * ↑t.val) * ↑(k i).val
      simp only [mul_inv_rev, Units.val_mul, mul_assoc]

end Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
