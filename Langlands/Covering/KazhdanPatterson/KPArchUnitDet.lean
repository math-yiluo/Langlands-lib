import Langlands.Covering.KazhdanPatterson.KPSplitAverageSmooth

/-! # Determinant norm one and the split centre at infinity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal Matrix.Norms.Operator
open MeasureTheory MeasureTheory.Measure Set

namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL AdelicBlockDeterminantCharacter
open Langlands.TraceFormula.ArchimedeanUnitary

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

/-- The subgroup of infinite matrices with determinant of norm one. -/
def kpArchUnitDet : Subgroup (InfiniteAdelicGL K n) :=
  (infiniteDeterminantNorm K n).toMonoidHom.ker

theorem isClosed_kpArchUnitDet : IsClosed (kpArchUnitDet K n : Set (InfiniteAdelicGL K n)) :=
  isClosed_singleton.preimage (infiniteDeterminantNorm K n).continuous

theorem kpMeanLogDet_eq_zero (hn : 0 < n) (g : InfiniteAdelicGL K n) :
    kpMeanLogDet K n g = 0 ↔ g ∈ kpArchUnitDet K n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change kpSplitLog (infiniteDeterminantNorm K n g) / n = 0 ↔ infiniteDeterminantNorm K n g = 1
  rw [div_eq_zero_iff, or_iff_left hn', ← kpSplitLog.injective.eq_iff
    (a := infiniteDeterminantNorm K n g) (b := 1)]
  simp [kpSplitLog]

variable {n} (hn : 0 < n)
local notation "G" => InfiniteAdelicGL K n
local notation "D" => kpArchUnitDet K n
local notation "z" => kpLogScalar K n
local notation "d" => kpMeanLogDet K n

/-- Project along the positive split centre. -/
def kpArchNormalize (hn : 0 < n) : G →ₜ* D where
  toFun g := ⟨z (-d g) * g, (kpMeanLogDet_eq_zero K n hn _).mp (by
    rw [kpMeanLogDet_scalar K n hn, neg_add_cancel])⟩
  map_one' := by
    apply Subtype.ext
    change z (-d 1) * 1 = 1
    rw [(kpMeanLogDet_eq_zero K n hn _).mpr (D).one_mem, neg_zero, kpLogScalar_zero, one_mul]
  map_mul' g h := by
    apply Subtype.ext
    change z (-d (g * h)) * (g * h) = (z (-d g) * g) * (z (-d h) * h)
    have hm : d (g * h) = d g + d h := by
      simp only [kpMeanLogDet, map_mul, kpSplitLog_mul, add_div]
    have hc : Commute (z (-d h)) g := Matrix.GeneralLinearGroup.scalar_commute _ _
    rw [hm, neg_add, kpLogScalar_add, mul_assoc, ← mul_assoc (z (-d h)), hc.eq,
      mul_assoc, mul_assoc]
  continuous_toFun := ((continuous_kpLogScalar K n).comp (continuous_kpMeanLogDet K n).neg).mul
    continuous_id |>.subtype_mk _

theorem kpArchNormalize_mul (g : G) :
    z (d g) * (kpArchNormalize K hn g).val = g := by
  change z (d g) * (z (-d g) * g) = g
  rw [← mul_assoc, ← kpLogScalar_add, add_neg_cancel, kpLogScalar_zero, one_mul]

theorem kpArchNormalize_split (t : ℝ) (u : D) : kpArchNormalize K hn (z t * u.val) = u := by
  apply Subtype.ext
  change z (-d (z t * u.val)) * (z t * u.val) = u.val
  rw [kpMeanLogDet_scalar K n hn, (kpMeanLogDet_eq_zero K n hn _).mpr u.property, add_zero,
    ← mul_assoc, ← kpLogScalar_add, neg_add_cancel, kpLogScalar_zero, one_mul]

theorem kpArchNormalize_coe (u : D) : kpArchNormalize K hn u.val = u := by
  simpa only [kpLogScalar_zero, one_mul] using kpArchNormalize_split K hn 0 u

/-- The two factors in the order for integrating first over the scalar line. -/
def kpArchUnitDetProduct (hn : 0 < n) : D × Multiplicative ℝ ≃ₜ* G where
  toFun p := z p.2.toAdd * p.1.val
  invFun g := (kpArchNormalize K hn g, Multiplicative.ofAdd (d g))
  left_inv p := by
    exact Prod.ext (kpArchNormalize_split K hn _ p.1) (by
      dsimp only
      rw [kpMeanLogDet_scalar K n hn, (kpMeanLogDet_eq_zero K n hn _).mpr p.1.property, add_zero]
      rfl)
  right_inv := kpArchNormalize_mul K hn
  map_mul' p q := by
    change z (p.2.toAdd + q.2.toAdd) * (p.1.val * q.1.val) = _
    have hc : Commute (z q.2.toAdd) p.1.val := Matrix.GeneralLinearGroup.scalar_commute _ _
    rw [kpLogScalar_add, mul_assoc, ← mul_assoc (z q.2.toAdd), hc.eq, mul_assoc, mul_assoc]
  continuous_toFun := ((continuous_kpLogScalar K n).comp
    (show Continuous (fun p : D × Multiplicative ℝ => p.2.toAdd) from continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := (kpArchNormalize K hn).continuous.prodMk (continuous_kpMeanLogDet K n)

private local instance : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)
private local instance : BorelSpace (Multiplicative ℝ) := inferInstanceAs (BorelSpace ℝ)

variable [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]

/-- Normalize the Haar measure of the determinant norm one subgroup using real
Lebesgue measure in log idele norm and the given full Haar measure. -/
theorem exists_kpArchUnitDet_measure (hn : 0 < n) :
    ∃ η : Measure D, η.IsHaarMeasure ∧
      MeasurePreserving (fun p : D × ℝ => z p.2 * p.1.val) (η.prod volume) m := by
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
  let : SecondCountableTopology D := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace D := (isClosed_kpArchUnitDet K n).locallyCompactSpace
  let η : Measure D := Measure.haar
  let v : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  let : SigmaFinite v := inferInstanceAs (SigmaFinite (volume : Measure ℝ))
  let : IsHaarMeasure v := {
    toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℝ))
    map_mul_left_eq_self := fun t => map_add_left_eq_self (volume : Measure ℝ) t.toAdd
    toIsOpenPosMeasure := inferInstanceAs (IsOpenPosMeasure (volume : Measure ℝ)) }
  let e := kpArchUnitDetProduct K hn
  let μ := (η.prod v).map e
  have : IsHaarMeasure μ := e.isHaarMeasure_map (η.prod v)
  let c := haarScalarFactor m μ
  have hc : 0 < c := haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨c • η, IsHaarMeasure.nnreal_smul η hc.ne', e.continuous.measurable, ?_⟩
  change ((c • η).prod v).map e = m
  rw [Measure.prod_smul_left, Measure.map_smul _ (show Measurable e from e.continuous.measurable).aemeasurable]
  exact (isMulLeftInvariant_eq_smul m μ).symm

/-- Haar measure on the determinant norm one subgroup in the given full normalization. -/
def kpArchUnitDetHaar (hn : 0 < n) := (exists_kpArchUnitDet_measure K m hn).choose

instance kpArchUnitDetHaar_isHaar (hn : 0 < n) : IsHaarMeasure (kpArchUnitDetHaar K m hn) :=
  (exists_kpArchUnitDet_measure K m hn).choose_spec.1

theorem kpArchUnitDetHaar_preserving (hn : 0 < n) :
    MeasurePreserving (fun p : D × ℝ => z p.2 * p.1.val) ((kpArchUnitDetHaar K m hn).prod volume) m :=
  (exists_kpArchUnitDet_measure K m hn).choose_spec.2

private theorem split_embedding (hn : 0 < n) :
    MeasurableEmbedding (fun p : D × ℝ => z p.2 * p.1.val) := by
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
  let : SecondCountableTopology D := TopologicalSpace.Subtype.secondCountableTopology _
  exact (kpArchUnitDetProduct K hn).toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem kpArchUnitDetHaar_unique (hn : 0 < n) (η : Measure D)
    (hp : MeasurePreserving (fun p : D × ℝ => z p.2 * p.1.val) (η.prod volume) m) :
    η = kpArchUnitDetHaar K m hn := by
  have he := (split_embedding K hn).map_injective
    (hp.map_eq.trans (kpArchUnitDetHaar_preserving K m hn).map_eq.symm)
  ext S hS
  have h := congrArg (fun μ : Measure (D × ℝ) => μ (S ×ˢ Icc 0 1)) he
  simpa only [prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one] using h

private theorem unitDet_sfinite_of_haar {A : Type*} [Group A] [TopologicalSpace A]
    [LocallyCompactSpace A] [SecondCountableTopology A] [MeasurableSpace A]
    (μ : Measure A) [μ.IsHaarMeasure] : SFinite μ := by infer_instance

theorem kpArchUnitDet_integral (hn : 0 < n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : G → E} (hF : Integrable F m) :
    (∫ g, F g ∂m) = ∫ u : D, ∫ t : ℝ, F (z t * u.val) ∂volume ∂kpArchUnitDetHaar K m hn := by
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology K n
  let : SecondCountableTopology D := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace D := (isClosed_kpArchUnitDet K n).locallyCompactSpace
  have : SFinite (kpArchUnitDetHaar K m hn) := unitDet_sfinite_of_haar _
  have hp := kpArchUnitDetHaar_preserving K m hn
  exact (hp.integral_comp (split_embedding K hn) F).symm.trans
    (integral_prod _ (hp.integrable_comp_of_integrable hF))

variable {K} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : InfiniteAdelicGL K n →* H →L[ℂ] H) (hπ : IsUnitaryRepresentation π)

/-- In a split eigenspace the uncompressed integrated operator is obtained by
integrating the corresponding Fourier average over determinant norm one. -/
theorem integratedKernel_eq_kpArchUnitDet (hn : 0 < n) (k : SmoothCompactKernel K n)
    (b : ℝ) (w : H) (hw : ∀ t : ℝ, π (z t) w = Complex.exp (↑(t * b) * Complex.I) • w) :
    integratedKernel m π hπ k w = ∫ u : D,
      kpBlockCentralAverage K n b k u.val • π u.val w ∂kpArchUnitDetHaar K m hn := by
  have hc : Continuous (fun g => π g w) := hπ.1.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun g => k.val.val g • π g w) m :=
    ((ArchimedeanGL.continuous K n k.val).smul hc).integrable_of_hasCompactSupport k.property.smul_right
  refine (kpArchUnitDet_integral K m hn hi).trans ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [kpBlockCentralAverage, ← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with t
  have hc' : Commute (z t) u.val := Matrix.GeneralLinearGroup.scalar_commute _ _
  rw [show π (z t * u.val) = π u.val * π (z t) by rw [hc'.eq, map_mul]]
  change _ • π u.val (π (z t) w) = _
  rw [hw, map_smul, mul_smul]

end Langlands.KazhdanPatterson
