import Langlands.BaseChange.EllipticWeylIntegration
import Langlands.BaseChange.SquareIntegrableCoefficientNonellipticVanishingStatement

/-! # Reduction of the nonelliptic quotient integral to orbital vanishing -/

noncomputable section

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory QuotientIntegration
open scoped ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The Selberg principle for conjugate square-integrable coefficients, expressed on
the actual left torus quotient with compatible Haar measures. -/
def SquareIntegrableCoefficientNonellipticOrbitalVanishingStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    let G := GeneralLinear n F
    ∀ [MeasurableSpace G] [BorelSpace G] (μG : Measure G) [μG.IsHaarMeasure]
      {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V),
      IsSquareIntegrable π → π.IsIrreducible →
      ∀ (v : V) (ℓ : SmoothDual π) (T : WeylTorus F n)
        (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
        (ν : Measure (LeftQuotient T.val)), IsCompatible T.val μG μT ν →
        ∀ t : T.regularPoints, ¬ IsRegularElliptic t.val.val →
          (∫ x, star (ℓ.val (π (T.ordinaryOrbitMap (x, t)) v)) ∂ν) = 0

/-- Ordinary Weyl integration on the determinant window reduces the central-quotient
vanishing to the Selberg principle for the coefficient. -/
def SquareIntegrableCoefficientNonellipticWeylReductionStatement.{u, uV} : Prop :=
  SquareIntegrableCoefficientNonellipticOrbitalVanishingStatement.{u, uV} →
    SquareIntegrableCoefficientNonellipticVanishingStatement.{u, uV}

theorem squareIntegrableCoefficientNonellipticWeylReduction.{u, uV} :
    SquareIntegrableCoefficientNonellipticWeylReductionStatement.{u, uV} := by
  classical
  intro hvanish F _ _ _ _ _ n hn G Z μ _ V _ _ π hπ hir Θ hΘ v ℓ Ψ hΨ hInt
  let Q := G ⧸ Z
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace Q := centralQuotientMeasurableSpace F n
  have : BorelSpace Q := centralQuotientBorelSpace F n
  let q : G → Q := QuotientGroup.mk
  let E := q '' {g : G | IsRegularElliptic g}
  have hE : IsOpen E := QuotientGroup.isOpenMap_coe _ (regularEllipticOpen F n)
  let Φ := Eᶜ.indicator Ψ
  have hΦ (g : G) : Φ (q g) =
      if IsRegularElliptic g then 0 else Θ g * star (ℓ.val (π g v)) := by
    have hg : q g ∈ E ↔ IsRegularElliptic g :=
      Set.ext_iff.mp (mk_preimage_image_regularElliptic (F := F) (n := n)) g
    by_cases he : IsRegularElliptic g
    · simp [Φ, hg, he]
    · simpa only [Φ, Set.indicator_apply, Set.mem_compl_iff, hg, he, not_false_eq_true,
        ite_true, ite_false] using hΨ g
  refine ⟨Φ, hΦ, hInt.indicator hE.measurableSet.compl, ?_⟩
  let μG : Measure G := Measure.haar
  have : μG.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let D := degreeWindow (determinantOrder F n) n 0
  have hD : MeasurableSet D := (isOpen_degreeWindow_determinantOrder F n 0).measurableSet
  let μWindow := windowMeasure F n μG
  have : μWindow.IsHaarMeasure := windowMeasure_isHaarMeasure F n hn μG
  have hIntWindow : Integrable Φ μWindow := by
    rw [Measure.isMulLeftInvariant_eq_smul μWindow μ]
    exact (hInt.indicator hE.measurableSet.compl).smul_measure (by simp)
  have hq : MeasurePreserving q (μG.restrict D) μWindow :=
    ⟨(QuotientGroup.isQuotientMap_mk (Subgroup.center G)).continuous.measurable, rfl⟩
  let f := D.indicator (Φ ∘ q)
  have hf : Integrable f μG :=
    (integrable_indicator_iff hD).mpr (hq.integrable_comp_of_integrable hIntWindow)
  suffices hz : ∫ g, f g ∂μG = 0 by
    rw [Measure.isMulLeftInvariant_eq_smul μ μWindow, integral_smul_nnreal_measure]
    have he : (∫ g, f g ∂μG) = ∫ y, Φ y ∂μWindow := by
      rw [integral_indicator hD]
      exact (integral_map hq.measurable.aemeasurable hIntWindow.aestronglyMeasurable).symm
    rw [← he, hz, smul_zero]
  obtain ⟨S, hS⟩ := WeylTorus.exists_representativeSet F n
  choose μT hμT hμTR ν hν using fun T : WeylTorus F n => T.exists_haar_compatible μG
  have hνSF (T : WeylTorus F n) : SFinite (ν T) := by
    have := (hν T).regular
    have := leftQuotient_locallyCompactSpace T.val
    have := Topology.IsOpenQuotientMap.secondCountableTopology
      (leftQuotient_isOpenQuotientMap T.val)
    infer_instance
  have hτSF (T : WeylTorus F n) : SFinite ((μT T).comap (Subtype.val : T.regularPoints → _)) := by
    have := hμT T
    exact T.sFinite_comap_regularPoints _
  have hw (T : WeylTorus F n) : Measurable T.discriminantWeight :=
    (T.isLocallyConstant_discriminantWeight T.weylDiscriminant_ne_zero).continuous.measurable
  have hpos (T : WeylTorus F n) (t : T.regularPoints) : 0 < T.discriminantWeight t :=
    T.discriminantWeight_pos t (T.weylDiscriminant_ne_zero t)
  obtain ⟨-, -, -, hWeyl⟩ := ordinaryWeylIntegralDecomposition F n μG S hS
    (fun T => ν T.val) (fun T => (μT T.val).comap Subtype.val) (fun T => T.val.discriminantWeight)
    (fun T => hνSF T.val) (fun T => hτSF T.val) (fun T => hw T.val)
    (fun T => Filter.Eventually.of_forall (hpos T.val))
    (fun T => by
      have := hμT T.val
      have := hμTR T.val
      exact ordinaryWeylHaarLocalPushforwards F n μG T.val (μT T.val) (ν T.val) (hν T.val))
    f hf.integrableOn
  have hconull : ∀ᵐ g ∂μG, g ∈ {g : G | IsRegularSemisimple g} := by
    have hz := (regularSemisimpleOpenConull F n).2 μG
    simpa using (measure_eq_zero_iff_ae_notMem.mp hz)
  rw [← Measure.restrict_eq_self_of_ae_mem hconull, hWeyl]
  refine (tsum_congr fun T => ?_).trans tsum_zero
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
  have := hμT T.val
  have := hμTR T.val
  let a := if t.val.val ∈ D ∧ ¬ IsRegularElliptic t.val.val then Θ t.val.val else 0
  have hpt (x : LeftQuotient T.val.val) :
      f (T.val.ordinaryOrbitMap (x, t)) =
        a * star (ℓ.val (π (T.val.ordinaryOrbitMap (x, t)) v)) := by
    induction x using Quotient.inductionOn with
    | h x =>
      change f (x⁻¹ * t.val.val * x) = a * star (ℓ.val (π (x⁻¹ * t.val.val * x) v))
      simp only [f, Set.indicator_apply, Function.comp_apply, D,
        inv_mul_mul_mem_degreeWindow_iff, hΦ, isRegularElliptic_inv_mul_mul_iff,
        hΘ _ x t.property, a]
      split_ifs <;> simp_all
  rw [WeylTorus.ordinaryOrbitIntegrand, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_const_mul]
  by_cases he : IsRegularElliptic t.val.val
  · simp [a, he]
  · rw [hvanish F n hn μG π hπ hir v ℓ T.val (μT T.val) (ν T.val) (hν T.val) t he,
      mul_zero, smul_zero, smul_zero]

end Langlands.BaseChange
