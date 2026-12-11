import Langlands.Analysis.WeightedBranchPushforward
import Langlands.Representation.RealReductive.ParabolicLeviConjugationPushforward
import Langlands.Representation.RealReductive.ParabolicLeviLangSubstitution

/-! # Integration over the regular Levi conjugation fibres -/

noncomputable section

open Function Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set Topology
open scoped NNReal ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "eG" => R.zeroGroupUnitsEquiv
local notation "eL" => P.leviSliceRangeEquiv
local notation "H" => P.leviSliceRange
local notation "Q" => ConjugationQuotient P.leviSliceRange
local notation "B" => (P.leviSlice × P.nilradicalSubgroup) × R.maximalCompact
local notation "mkQ" => ConjugationQuotient.mk P.leviSliceRange

/-- The source of all local conjugation branches above ambient regular points. -/
def leviConjugationRegularSet : Set Q := {q | R.IsRegular (P.leviConjugation q : G)}

theorem isOpen_leviConjugationRegularSet : IsOpen P.leviConjugationRegularSet :=
  R.isOpen_regularZeroGroup.preimage P.continuous_leviConjugation

variable (a : P.leviSlice → ℂ) (ha : ∀ l z : P.leviSlice, a (l * z * l⁻¹) = a z)
  (w : R.zeroGroup → ℂ)

/-- The quotient integrand is the test function times the Levi class function,
divided by the square root of the transverse density. -/
def leviConjugationIntegrand (q : Q) : ℂ :=
  w (P.leviConjugation q) *
    ConjugationQuotient.lift H (fun _ z => a ((eL).symm z))
      (fun l _ z => by simpa only [map_mul, map_inv] using ha ((eL).symm l) ((eL).symm z)) q /
    (Real.sqrt (P.leviConjugationDensity q).toReal : ℂ)

theorem leviConjugationIntegrand_mk (hI : R.IsInnerType) (x : R.zeroGroup) (z : P.leviSlice) :
    let l : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
    P.leviConjugationIntegrand a ha w (mkQ (eG x) (eL z)) =
      w (P.leviConjugation (mkQ (eG x) (eL z))) * a z /
        ((P.nilradicalLangJacobian l * Real.exp (P.rho (P.splitCoord l)) : ℝ) : ℂ) := by
  let l : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
  have hJ : 0 ≤ P.nilradicalLangJacobian l := abs_nonneg _
  dsimp only [leviConjugationIntegrand]
  rw [ConjugationQuotient.lift_mk, (eL).symm_apply_apply, P.leviConjugationDensity_mk hI,
    ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (mul_nonneg hJ (Real.exp_pos _).le)]

/-- The coordinate integrand for Levi measure weighted by the Lang Jacobian. -/
def leviConjugationCoordinateIntegrand (p : B) : ℂ :=
  let l : P.leviSubgroup := ⟨(p.1.1 : R.zeroGroup), p.1.1.property⟩
  w (P.leviConjugation (P.leviConjugationRepresentative p)) * a p.1.1 *
    (Real.exp (P.rho (P.splitCoord l)) : ℂ)

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

theorem measurable_leviConjugationIntegrand (hc : Continuous a) (hw : Measurable w) :
    Measurable (P.leviConjugationIntegrand a ha w) := by
  refine (hw.comp P.continuous_leviConjugation.measurable).mul ?_ |>.div ?_
  · apply Continuous.measurable
    exact ConjugationQuotient.continuous_lift H _ _
      (hc.comp ((eL).symm.continuous.comp continuous_snd))
  · exact Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp P.measurable_leviConjugationDensity.ennreal_toReal)

/-- A Levi class function continuous on the ambient regular slice and zero on its
complement gives measurable quotient weights. -/
theorem measurable_leviConjugationIntegrand_of_continuousOn_regular
    (hR : R.IsConnectedRealPoints)
    (hc : ContinuousOn a {z : P.leviSlice | R.IsRegular (z : G)})
    (hzero : ∀ z : P.leviSlice, ¬ R.IsRegular (z : G) → a z = 0)
    (hw : Measurable w) : Measurable (P.leviConjugationIntegrand a ha w) := by
  classical
  let F := ConjugationQuotient.lift H (fun _ z => a ((eL).symm z))
    (fun l _ z => by simpa only [map_mul, map_inv] using ha ((eL).symm l) ((eL).symm z))
  have hreg (x : R.zeroGroupToUnits.range) (z : H) :
      mkQ x z ∈ P.leviConjugationRegularSet ↔ R.IsRegular ((eL).symm z : G) := by
    let g := (eG).symm x
    let l := (eL).symm z
    have heq : mkQ x z = mkQ (eG g) (eL l) := by simp only [g, l, ContinuousMulEquiv.apply_symm_apply]
    change R.IsRegular (P.leviConjugation (mkQ x z) : G) ↔ R.IsRegular (l : G)
    rw [heq, P.leviConjugation_mk]
    have hd := R.weylDiscriminant_conj hR (g : G)⁻¹ (l : G)
    rw [inv_inv] at hd
    change R.weylDiscriminant ((g : G)⁻¹ * (l : G) * g) ≠ 0 ↔ R.IsRegular (l : G)
    rw [hd]
    rfl
  have hFc : ContinuousOn F P.leviConjugationRegularSet := by
    apply ((ConjugationQuotient.isOpenQuotientMap_mk H).isQuotientMap.continuousOn_isOpen_iff
      P.isOpen_leviConjugationRegularSet).mpr
    exact hc.comp ((eL).symm.continuous.comp continuous_snd).continuousOn
      (fun p hp => (hreg p.1 p.2).mp hp)
  have hF0 : ∀ q ∉ P.leviConjugationRegularSet, F q = 0 := by
    intro q hq
    obtain ⟨⟨x, z⟩, rfl⟩ := Quotient.exists_rep q
    exact hzero ((eL).symm z) (fun hz => hq ((hreg x z).mpr hz))
  have hFm : Measurable F := by
    have hp : P.leviConjugationRegularSet.piecewise F (fun _ => 0) = F := by
      funext q
      by_cases hq : q ∈ P.leviConjugationRegularSet
      · exact piecewise_eq_of_mem _ _ _ hq
      · rw [piecewise_eq_of_notMem _ _ _ hq, hF0 q hq]
    rw [← hp]
    exact hFc.measurable_piecewise continuousOn_const P.isOpen_leviConjugationRegularSet.measurableSet
  exact ((hw.comp P.continuous_leviConjugation.measurable).mul hFm).div
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp P.measurable_leviConjugationDensity.ennreal_toReal))

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
private theorem density_smul_leviConjugationIntegrand (hI : R.IsInnerType) :
    (fun q => (P.leviConjugationDensity q).toReal • P.leviConjugationIntegrand a ha w q) ∘
        P.leviConjugationRepresentative =
      fun p : B => (P.leviNilradicalLangDensity p.1.1).toReal •
        P.leviConjugationCoordinateIntegrand a w p := by
  funext p
  let x : R.zeroGroup := ⟨p.1.2, P.nilradicalSubgroup_le_zeroGroup p.1.2.property⟩ *
    (R.maximalCompactZeroGroupEquiv p.2 : R.zeroGroup)
  let l : P.leviSubgroup := ⟨(p.1.1 : R.zeroGroup), p.1.1.property⟩
  have hJ : 0 ≤ P.nilradicalLangJacobian l := abs_nonneg _
  have hp : P.leviConjugationRepresentative p = mkQ (eG x) (eL p.1.1) := rfl
  rw [comp_apply, hp, P.leviConjugationIntegrand_mk a ha w hI,
    P.leviConjugationDensity_mk hI, ENNReal.toReal_ofReal (sq_nonneg _)]
  dsimp only [leviNilradicalLangDensity, leviConjugationCoordinateIntegrand]
  rw [ENNReal.toReal_ofReal hJ, hp]
  let J := P.nilradicalLangJacobian l
  let E := Real.exp (P.rho (P.splitCoord l))
  let y := w (P.leviConjugation (mkQ (eG x) (eL p.1.1))) * a p.1.1
  change ((J * E) ^ 2) • (y / ((J * E : ℝ) : ℂ)) = J • (y * (E : ℂ))
  have hsquare (r t : ℂ) : r ^ 2 * (t / r) = r * t := by
    by_cases hr : r = 0
    · simp [hr]
    · field_simp
  rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_pow, hsquare, Complex.ofReal_mul]
  ring

variable [MeasurableSpace P.leviSlice] [BorelSpace P.leviSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] [BorelSpace P.nilradicalSubgroup] in
private theorem prod_leviNilradicalLangDensity (μL : Measure P.leviSlice)
    (μN : Measure P.nilradicalSubgroup) [SFinite μN] :
    ((μL.withDensity P.leviNilradicalLangDensity).prod μN).prod R.maximalCompactHaar =
      ((μL.prod μN).prod R.maximalCompactHaar).withDensity
        (fun p : B => P.leviNilradicalLangDensity p.1.1) := by
  have hN : Measurable (1 : P.nilradicalSubgroup → ℝ≥0∞) := measurable_const
  have hK : Measurable (1 : R.maximalCompact → ℝ≥0∞) := measurable_const
  have hJ := P.continuous_leviNilradicalLangDensity.measurable
  have hJN : Measurable (fun z : P.leviSlice × P.nilradicalSubgroup =>
      P.leviNilradicalLangDensity z.1 * (1 : P.nilradicalSubgroup → ℝ≥0∞) z.2) :=
    (hJ.comp measurable_fst).mul (hN.comp measurable_snd)
  calc
    _ = ((μL.withDensity P.leviNilradicalLangDensity).prod
          (μN.withDensity 1)).prod (R.maximalCompactHaar.withDensity 1) := by
      simp only [withDensity_one]
    _ = _ := by
      rw [prod_withDensity hJ hN, prod_withDensity hJN hK]
      simp only [Pi.one_apply, mul_one]

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
private theorem integrable_and_integral_leviConjugationIntegrand (hI : R.IsInnerType)
    (hF : Measurable (P.leviConjugationIntegrand a ha w))
    (c : ℝ≥0) (μL : Measure P.leviSlice) (μN : Measure P.nilradicalSubgroup)
    [SFinite μL] [SFinite μN]
    (hi : Integrable (P.leviConjugationCoordinateIntegrand a w)
      (((μL.withDensity P.leviNilradicalLangDensity).prod μN).prod R.maximalCompactHaar)) :
    let m := (P.leviConjugationMeasure c μL μN).withDensity P.leviConjugationDensity
    Integrable (P.leviConjugationIntegrand a ha w) m ∧
      (∫ q, P.leviConjugationIntegrand a ha w q ∂m) =
        ((c : ℝ) : ℂ) * ∫ p, P.leviConjugationCoordinateIntegrand a w p
          ∂(((μL.withDensity P.leviNilradicalLangDensity).prod μN).prod R.maximalCompactHaar) := by
  let := R.secondCountableTopology
  let := R.secondCountableTopology_zeroGroup
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let μ0 := (μL.prod μN).prod R.maximalCompactHaar
  let μQ := P.leviConjugationMeasure c μL μN
  let d := P.leviConjugationDensity
  let D := fun p : B => P.leviNilradicalLangDensity p.1.1
  let F := P.leviConjugationIntegrand a ha w
  let I := P.leviConjugationCoordinateIntegrand a w
  let F' := fun q => (d q).toReal • F q
  have hd := P.measurable_leviConjugationDensity
  have hD : Measurable D := P.continuous_leviNilradicalLangDensity.measurable.comp
    (measurable_fst.comp measurable_fst)
  have hDtop : ∀ᵐ p ∂μ0, D p < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hdt : ∀ᵐ q ∂μQ, d q < ∞ := by
    refine Filter.Eventually.of_forall fun q => ?_
    obtain ⟨⟨x, z⟩, rfl⟩ := Quotient.exists_rep q
    change P.leviConjugationDensity (mkQ x z) < ∞
    rw [← (eG).apply_symm_apply x, ← (eL).apply_symm_apply z, P.leviConjugationDensity_mk hI]
    exact ENNReal.ofReal_lt_top
  have hF' : Measurable F' := hd.ennreal_toReal.smul hF
  have hr := P.continuous_leviConjugationRepresentative.measurable
  have hDmeasure := P.prod_leviNilradicalLangDensity μL μN
  have hqmeasure := P.leviConjugationMeasure_eq_smul_map c μL μN
  have hcomp := P.density_smul_leviConjugationIntegrand a ha w hI
  change F' ∘ P.leviConjugationRepresentative = (fun p => (D p).toReal • I p) at hcomp
  rw [hDmeasure] at hi
  have hi' := (integrable_withDensity_iff_integrable_smul' hD hDtop).mp hi
  have hiQ : Integrable F' μQ := by
    rw [show μQ = c • μ0.map P.leviConjugationRepresentative from hqmeasure]
    refine ((integrable_map_measure hF'.aestronglyMeasurable hr.aemeasurable).mpr ?_).smul_measure_nnreal
    rwa [hcomp]
  change Integrable F (μQ.withDensity d) ∧ (∫ q, F q ∂μQ.withDensity d) = _
  refine ⟨(integrable_withDensity_iff_integrable_smul' hd hdt).mpr hiQ, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hd hdt]
  change ∫ q, F' q ∂μQ = _
  rw [show μQ = c • μ0.map P.leviConjugationRepresentative from hqmeasure,
    integral_smul_nnreal_measure, integral_map hr.aemeasurable hF'.aestronglyMeasurable]
  change (c : ℝ) • (∫ p, (F' ∘ P.leviConjugationRepresentative) p ∂μ0) = _
  rw [hcomp, ← integral_withDensity_eq_integral_toReal_smul hD hDtop,
    ← hDmeasure, Complex.real_smul]

omit [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] in
private theorem ae_leviConjugationRegularSet (hR : R.IsConnectedRealPoints) (c : ℝ≥0)
    (μL : Measure P.leviSlice) (μN : Measure P.nilradicalSubgroup)
    [IsHaarMeasure μL] [SFinite μL] [SFinite μN] :
    ∀ᵐ q ∂P.leviConjugationMeasure c μL μN, q ∈ P.leviConjugationRegularSet := by
  let := R.secondCountableTopology
  let := R.secondCountableTopology_zeroGroup
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let μ0 := (μL.prod μN).prod R.maximalCompactHaar
  have hr := P.continuous_leviConjugationRepresentative.measurable
  rw [P.leviConjugationMeasure_eq_smul_map]
  apply Measure.ae_smul_measure _ c
  refine (ae_map_iff hr.aemeasurable P.isOpen_leviConjugationRegularSet.measurableSet).mpr ?_
  have hf : QuasiMeasurePreserving (fun p : B => p.1.1) μ0 μL :=
    quasiMeasurePreserving_fst.comp quasiMeasurePreserving_fst
  filter_upwards [hf.ae (P.ae_isRegular_leviSlice hR μL)] with p hp
  let x : R.zeroGroup := ⟨p.1.2, P.nilradicalSubgroup_le_zeroGroup p.1.2.property⟩ *
    (R.maximalCompactZeroGroupEquiv p.2 : R.zeroGroup)
  change R.IsRegular (P.leviConjugation (mkQ (eG x) (eL p.1.1)) : G)
  rw [P.leviConjugation_mk]
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
    (R.isRegular_conjugate_iff ((x⁻¹ : R.zeroGroup) : G) ((p.1.1 : R.zeroGroup) : G)).mpr hp

set_option maxHeartbeats 600000 in
/-- Integrating the weights summed over the branches above the regular locus gives
the integral in Levi, nilradical and compact coordinates with the Haar scalar. -/
theorem integrable_leviConjugationFiberSum_of_measurable (hR : R.IsConnectedRealPoints)
    (hF : Measurable (P.leviConjugationIntegrand a ha w))
    (μ : Measure R.zeroGroup) (μL : Measure P.leviSlice) (μN : Measure P.nilradicalSubgroup)
    [IsHaarMeasure μ] [IsHaarMeasure μL] [SFinite μL] [SFinite μN]
    (c : ℝ≥0) (hμ : μ = c • ((μL.prod μN).prod R.maximalCompactHaar).map P.inducingSliceCompactMul)
    (hi : Integrable (P.leviConjugationCoordinateIntegrand a w)
      (((μL.withDensity P.leviNilradicalLangDensity).prod μN).prod R.maximalCompactHaar)) :
    let F := Analysis.restrictedFiberSum P.leviConjugation P.leviConjugationRegularSet
      (P.leviConjugationIntegrand a ha w)
    Integrable F μ ∧ (∫ g, F g ∂μ) =
      ((c : ℝ) : ℂ) * ∫ p, P.leviConjugationCoordinateIntegrand a w p
        ∂(((μL.withDensity P.leviNilradicalLangDensity).prod μN).prod R.maximalCompactHaar) := by
  let : SecondCountableTopology R.zeroGroupToUnits.range := secondCountableTopology_subgroup _
  let m := (P.leviConjugationMeasure c μL μN).withDensity P.leviConjugationDensity
  let hI := connectedRealPointsInnerType A G R hR
  obtain ⟨hm, hint⟩ := P.integrable_and_integral_leviConjugationIntegrand a ha w hI hF c μL μN hi
  obtain ⟨hfi, heq⟩ := Analysis.integrable_restrictedFiberSum_of_locally P.leviConjugation
    P.continuous_leviConjugation.measurable m μ P.isOpen_leviConjugationRegularSet.measurableSet
    (fun q hq => by
      obtain ⟨U, hqU, hU, he, hmap⟩ := P.exists_leviConjugation_pushforward hR μ μL μN c hμ q hq
      exact ⟨U, hqU, hU, he.measurableEmbedding, hmap⟩)
    (P.leviConjugationIntegrand a ha w) hF hm.integrableOn
  have hae : ∀ᵐ q ∂m, q ∈ P.leviConjugationRegularSet :=
    (withDensity_absolutelyContinuous _ _).ae_le (P.ae_leviConjugationRegularSet hR c μL μN)
  rw [Measure.restrict_eq_self_of_ae_mem hae] at heq
  exact ⟨hfi, heq.trans hint⟩

/-- In the continuous case, measurability follows from the continuity of the descended
Levi class function. -/
theorem integrable_leviConjugationFiberSum (hR : R.IsConnectedRealPoints)
    (hc : Continuous a) (hw : Measurable w)
    (μ : Measure R.zeroGroup) (μL : Measure P.leviSlice) (μN : Measure P.nilradicalSubgroup)
    [IsHaarMeasure μ] [IsHaarMeasure μL] [SFinite μL] [SFinite μN]
    (c : ℝ≥0) (hμ : μ = c • ((μL.prod μN).prod R.maximalCompactHaar).map P.inducingSliceCompactMul)
    (hi : Integrable (P.leviConjugationCoordinateIntegrand a w)
      (((μL.withDensity P.leviNilradicalLangDensity).prod μN).prod R.maximalCompactHaar)) :
    let F := Analysis.restrictedFiberSum P.leviConjugation P.leviConjugationRegularSet
      (P.leviConjugationIntegrand a ha w)
    Integrable F μ ∧ (∫ g, F g ∂μ) =
      ((c : ℝ) : ℂ) * ∫ p, P.leviConjugationCoordinateIntegrand a w p
        ∂(((μL.withDensity P.leviNilradicalLangDensity).prod μN).prod R.maximalCompactHaar) :=
  P.integrable_leviConjugationFiberSum_of_measurable a ha w hR
    (P.measurable_leviConjugationIntegrand a ha w hc hw) μ μL μN c hμ hi

end Langlands.RealReductive.ParabolicPair
