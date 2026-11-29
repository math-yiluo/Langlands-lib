import Langlands.JacquetLanglands.DivisionWeylWindow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Weyl measure comparison for class functions on the division central quotient -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.BaseChange Langlands.QuotientIntegration
open MeasureTheory Measure Set _root_.Topology
open scoped ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

variable (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  [MeasurableSpace Dˣ] [BorelSpace Dˣ] [MeasurableSpace (Dˣ ⧸ Subgroup.center Dˣ)]
  [BorelSpace (Dˣ ⧸ Subgroup.center Dˣ)]

/-- The part of the determinant-window measure coming from regular division units. -/
def divisionRegularWindowMeasure (μ : Measure Dˣ) : Measure (Dˣ ⧸ Subgroup.center Dˣ) :=
  ((μ.restrict {g | IsRegular F D g}).restrict (divisionDeterminantWindow F D)).map QuotientGroup.mk

variable {F D}

/-- A function vanishing on the images of nonregular points is integrable for the full
    determinant-window measure exactly when it is integrable for its regular part. -/
theorem integrable_divisionWindowMeasure_iff {μ : Measure Dˣ}
    {f : Dˣ ⧸ Subgroup.center Dˣ → ℂ} (hf : Measurable f)
    (hzero : ∀ g : Dˣ, ¬ IsRegular F D g → f (QuotientGroup.mk g) = 0) :
    Integrable f (divisionWindowMeasure F D μ) ↔ Integrable f (divisionRegularWindowMeasure F D μ) := by
  let q : Dˣ → Dˣ ⧸ Subgroup.center Dˣ := QuotientGroup.mk
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable
  let R := {g : Dˣ | IsRegular F D g}
  have hRm : MeasurableSet R := (isOpen_regularDivision F D).measurableSet
  have hWm := (isClopen_divisionDeterminantWindow F D).2.measurableSet
  rw [divisionWindowMeasure, divisionRegularWindowMeasure,
    μ.restrict_comm hWm,
    integrable_map_measure hf.aestronglyMeasurable hq.aemeasurable,
    integrable_map_measure hf.aestronglyMeasurable hq.aemeasurable]
  have he : R.indicator (f ∘ q) = f ∘ q := indicator_eq_self.mpr fun g hg => by
    by_contra hr
    exact hg (hzero g hr)
  change Integrable (f ∘ q) (μ.restrict (divisionDeterminantWindow F D)) ↔
    IntegrableOn (f ∘ q) R (μ.restrict (divisionDeterminantWindow F D))
  rw [← integrable_indicator_iff hRm, he]

omit [CharZero F] in
/-- The integral of a function vanishing on the images of nonregular points is unchanged
    by restriction to the regular determinant window. -/
theorem integral_divisionWindowMeasure_eq {μ : Measure Dˣ}
    {f : Dˣ ⧸ Subgroup.center Dˣ → ℂ} (hf : Measurable f)
    (hzero : ∀ g : Dˣ, ¬ IsRegular F D g → f (QuotientGroup.mk g) = 0) :
    (∫ z, f z ∂divisionWindowMeasure F D μ) = ∫ z, f z ∂divisionRegularWindowMeasure F D μ := by
  let q : Dˣ → Dˣ ⧸ Subgroup.center Dˣ := QuotientGroup.mk
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable
  have hWm := (isClopen_divisionDeterminantWindow F D).2.measurableSet
  rw [divisionWindowMeasure, divisionRegularWindowMeasure, μ.restrict_comm hWm,
    integral_map hq.aemeasurable hf.aestronglyMeasurable,
    integral_map hq.aemeasurable hf.aestronglyMeasurable]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := {g : Dˣ | IsRegular F D g}) (f := fun g => f (q g)) hzero).symm

variable [IsTopologicalGroup Dˣ]

/-- On a conjugation-invariant function, the central-quotient Weyl pushforward is the sum of
    normalized torus pushforwards multiplied by the ambient central quotient mass. -/
theorem map_divisionRegularWindowMeasure (μ : Measure Dˣ) [μ.IsHaarMeasure]
    (S : Set (DivisionWeylTorus F D)) (hS : DivisionWeylTorus.IsRepresentativeSet S)
    (μT : ∀ T : S, Measure T.val.val) [∀ T : S, (μT T).IsHaarMeasure]
    [∀ T : S, (μT T).IsMulRightInvariant]
    (ν : ∀ T : S, Measure (LeftQuotient T.val.val))
    (hν : ∀ T : S, IsCompatible T.val.val μ (μT T) (ν T))
    {X : Type v} [MeasurableSpace X] {f : Dˣ ⧸ Subgroup.center Dˣ → X}
    (hf : Measurable f)
    (hconj : ∀ x y : Dˣ, f (QuotientGroup.mk (x⁻¹ * y * x)) = f (QuotientGroup.mk y)) :
    (divisionRegularWindowMeasure F D μ).map f =
      (divisionWindowMeasure F D μ univ) • (Measure.sum fun T : S =>
        T.val.centralOrbitMeasure (μT T)).map f := by
  let q : Dˣ → Dˣ ⧸ Subgroup.center Dˣ := QuotientGroup.mk
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable
  let W := divisionDeterminantWindow F D
  have hWm : MeasurableSet W := (isClopen_divisionDeterminantWindow F D).2.measurableSet
  have hmass : divisionWindowMeasure F D μ univ = μ W := by
    rw [divisionWindowMeasure_apply F D μ MeasurableSet.univ, preimage_univ, univ_inter]
  obtain ⟨_, hWeyl⟩ := DivisionWeylTorus.measureDecomposition μ S hS μT ν hν
  ext A hA
  let B := (f ∘ q) ⁻¹' A ∩ W
  have hB : MeasurableSet B := ((hf.comp hq) hA).inter hWm
  rw [divisionRegularWindowMeasure, Measure.map_map hf hq, Measure.map_apply (hf.comp hq) hA,
    Measure.restrict_apply ((hf.comp hq) hA), hWeyl, Measure.sum_apply _ hB,
    Measure.smul_apply, Measure.map_apply hf hA, Measure.sum_apply _ (hf hA), hmass,
    smul_eq_mul, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro T
  let τ := (μT T).comap (Subtype.val : T.val.regularPoints → T.val.val)
  let w (t : T.val.regularPoints) := (T.val.discriminantWeight t : ℝ≥0∞)
  let π (t : T.val.regularPoints) := q t.val.val
  have hπ : Measurable π := hq.comp (measurable_subtype_coe.comp measurable_subtype_coe)
  let V := π ⁻¹' (f ⁻¹' A)
  have hV : MeasurableSet V := hπ (hf hA)
  let U := V ∩ T.val.windowPoints
  have hU : MeasurableSet U := hV.inter
    (hWm.preimage (continuous_subtype_val.comp continuous_subtype_val).measurable)
  have hw : Measurable w :=
    T.val.isLocallyConstant_discriminantWeight.continuous.measurable.coe_nnreal_ennreal
  have hpre : T.val.orbitMap ⁻¹' B = univ ×ˢ U := by
    ext z
    obtain ⟨r, t⟩ := z
    obtain ⟨x, rfl⟩ : ∃ x, leftQuotientMap T.val.val x = r := Quotient.exists_rep r
    have hdeg : divisionNormOrder F D (x⁻¹ * t.val.val * x) = divisionNormOrder F D t.val.val := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
    have hmem : x⁻¹ * t.val.val * x ∈ W ↔ t.val.val ∈ W := by
      unfold W divisionDeterminantWindow degreeWindow
      simp only [mem_ofPred_eq, hdeg]
    change (f (q (T.val.orbitMap (leftQuotientMap T.val.val x, t))) ∈ A ∧
      T.val.orbitMap (leftQuotientMap T.val.val x, t) ∈ W) ↔ True ∧ (f (q t.val.val) ∈ A ∧ t.val.val ∈ W)
    simp only [DivisionWeylTorus.orbitMap_mk, q, hconj, hmem, true_and]
  let : LocallyCompactSpace Dˣ := units_locallyCompactSpace F D
  let : IsTopologicalRing D := isTopologicalRing F D
  let : SecondCountableTopology Dˣ := DivisionWeylTorus.units_secondCountableTopology (F := F)
  let : CompactSpace (LeftQuotient T.val.val) :=
    compactSpace_leftQuotient_divisionUnits F D _ T.val.center_le
  let : (ν T).Regular := (hν T).regular
  let : IsFiniteMeasure (ν T) := ⟨isCompact_univ.measure_lt_top⟩
  let : LocallyCompactSpace T.val.val := T.val.isClosed_subgroup.locallyCompactSpace
  let : SecondCountableTopology T.val.val := IsInducing.subtypeVal.secondCountableTopology
  let emb : MeasurableEmbedding (Subtype.val : T.val.regularPoints → T.val.val) :=
    MeasurableEmbedding.subtype_coe T.val.isOpen_regularPoints.measurableSet
  let : SigmaFinite τ := SigmaFinite.of_map _ emb.measurable.aemeasurable (by
    change SigmaFinite ((μT T).comap (Subtype.val : T.val.regularPoints → T.val.val) |>.map Subtype.val)
    rw [emb.map_comap, Subtype.range_coe]
    infer_instance)
  have hterm : (T.val.weightedOrbitMeasure (ν T) (μT T)).map T.val.orbitMap B =
      (∫⁻ t, w t ∂τ.restrict U) * ν T univ := by
    rw [Measure.map_apply T.val.continuous_orbitMap.measurable hB, hpre,
      DivisionWeylTorus.weightedOrbitMeasure, withDensity_apply _ (MeasurableSet.univ.prod hU)]
    change (∫⁻ z, w z.2 ∂(((ν T).prod τ).restrict (univ ×ˢ U))) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [lintegral_prod (μ := ν T) (ν := τ.restrict U)
      (fun z : LeftQuotient T.val.val × T.val.regularPoints => w z.2)
      (hw.comp measurable_snd).aemeasurable]
    change (∫⁻ _ : LeftQuotient T.val.val, (∫⁻ t, w t ∂τ.restrict U) ∂ν T) = _
    rw [lintegral_const]
  have htorus : T.val.centralOrbitMeasure (μT T) (f ⁻¹' A) =
      ((Nat.card T.val.RationalWeylGroup : ℝ≥0∞)⁻¹ * (T.val.windowVolume (μT T))⁻¹) *
        ∫⁻ t, w t ∂τ.restrict U := by
    rw [DivisionWeylTorus.centralOrbitMeasure, Measure.smul_apply, Measure.map_apply hπ (hf hA),
      withDensity_apply _ hV, Measure.restrict_restrict hV]
    rfl
  have hmassT := T.val.measure_window_eq_mul μ (μT T) (ν T) (hν T)
  have hnormal : μ W * ((Nat.card T.val.RationalWeylGroup : ℝ≥0∞)⁻¹ *
      (T.val.windowVolume (μT T))⁻¹) =
      (Nat.card T.val.RationalWeylGroup : ℝ≥0∞)⁻¹ * ν T univ := by
    rw [show μ W = _ from hmassT]
    calc
      _ = (T.val.windowVolume (μT T) * (T.val.windowVolume (μT T))⁻¹) *
          ((Nat.card T.val.RationalWeylGroup : ℝ≥0∞)⁻¹ * ν T univ) := by ac_rfl
      _ = _ := by
        rw [ENNReal.mul_inv_cancel (T.val.windowVolume_pos (μT T)).ne'
          (T.val.windowVolume_lt_top (μT T)).ne, one_mul]
  rw [Measure.smul_apply, hterm, htorus, ← mul_assoc (μ W), hnormal]
  ac_rfl

end Langlands.JacquetLanglands
