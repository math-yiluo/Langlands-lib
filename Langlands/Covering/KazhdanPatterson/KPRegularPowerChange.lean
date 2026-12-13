import Langlands.Covering.KazhdanPatterson.KPRegularPowerJacobian
import Langlands.Analysis.Local.StrictDerivativeBallChart
import Langlands.Analysis.Local.AffineQuotientHaar
import Langlands.Analysis.Local.AffineUnitBalls
import Langlands.Analysis.Local.WeightedProductChart
import Langlands.BaseChange.UnitsAffineHaar
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.BaseChange.WeylHaarScaling
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Local change of variables for the regular power map -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands Langlands.Analysis Filter MeasureTheory Metric Set _root_.Topology
open scoped NNReal

/-- The power map written in affine charts at `x` and `x ^ n`. -/
def kpPowerChart {R : Type} [Ring R] (n : ℕ) (x : Rˣ) (y : R) : R :=
  ((1 + y) * x.val) ^ n * ((x ^ n)⁻¹).val - 1

theorem kpPowerChart_zero {R : Type} [Ring R] (n : ℕ) (x : Rˣ) :
    kpPowerChart n x 0 = 0 := by
  simp only [kpPowerChart, add_zero, one_mul, ← Units.val_pow_eq_pow_val, Units.mul_inv, sub_self]

private theorem chart_deriv {F R : Type} [NontriviallyNormedField F] [NormedRing R]
    [NormedAlgebra F R] (n : ℕ) (x : Rˣ) :
    ∃ L : R →L[F] R, HasStrictFDerivAt (fun y : R => ((1 + y) * x.val) ^ n * ((x ^ n)⁻¹).val) L 0 ∧
      ∀ y, L y = ∑ i ∈ Finset.range n, (x ^ i).val * y * ((x ^ i)⁻¹).val := by
  induction n with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    simp only [pow_zero]
    exact hasStrictFDerivAt_const _ _
  | succ n ih =>
    obtain ⟨L, hL, h⟩ := ih
    have hD := (((ContinuousLinearMap.id F R).hasStrictFDerivAt (x := 0)).const_add (1 : R)
      |>.const_mul (x ^ n).val).mul_const' ((x ^ n)⁻¹).val
    have he (y : R) : ((1 + y) * x.val) ^ (n + 1) * ((x ^ (n + 1))⁻¹).val =
        ((1 + y) * x.val) ^ n * ((x ^ n)⁻¹).val * ((x ^ n).val * (1 + y) * ((x ^ n)⁻¹).val) := by
      rw [pow_succ, pow_succ, mul_inv_rev, Units.val_mul]
      simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
    simp_rw [he]
    refine ⟨_, hL.mul' hD, ?_⟩
    intro y
    simp only [add_zero, one_mul, ← Units.val_pow_eq_pow_val, Units.mul_inv, _root_.smul_apply,
      _root_.add_apply, op_smul_eq_mul, smul_eq_mul, ContinuousLinearMap.id_apply, mul_one,
      h, Finset.sum_range_succ]
    abel

section Transport

variable {F R : Type} [NontriviallyNormedField F] [NormedRing R] [NormedAlgebra F R]
    [IsUltrametricDist R] [ProperSpace R] [MeasurableSpace R] [BorelSpace R]
    [MeasurableSpace Rˣ] [BorelSpace Rˣ]

private def coord (z g : Rˣ) : R := unitAffine (g * z⁻¹)

omit [IsUltrametricDist R] [MeasurableSpace R] [BorelSpace R] [MeasurableSpace Rˣ] [BorelSpace Rˣ] in
private theorem coord_open (z : Rˣ) : IsOpenEmbedding (coord z) :=
  isOpenEmbedding_unitAffine.comp (Homeomorph.mulRight z⁻¹).isOpenEmbedding

omit [IsUltrametricDist R] [ProperSpace R] [MeasurableSpace R] [BorelSpace R] [MeasurableSpace Rˣ] [BorelSpace Rˣ] in
private theorem coord_power (n : ℕ) (x g : Rˣ) :
    coord (x ^ n) (g ^ n) = kpPowerChart n x (coord x g) := by
  simp only [coord, unitAffine, kpPowerChart, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [add_comm, sub_add_cancel, mul_assoc, Units.inv_mul, mul_one]

omit [IsUltrametricDist R] in
private theorem coord_haar (μ : Measure Rˣ) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ξ : Measure R) (K : Set Rˣ) {c : ℝ≥0}
    (hK : (μ.restrict K).map unitAffine = c • ξ.restrict (unitAffine '' K))
    (z : Rˣ) (B : Set R) (hB : IsOpen B) (hsub : B ⊆ unitAffine '' K) :
    coord z '' (coord z ⁻¹' B) = B ∧
    (μ.restrict (coord z ⁻¹' B)).map (coord z) = c • ξ.restrict B := by
  have he : unitAffine '' (unitAffine ⁻¹' B : Set Rˣ) = B :=
    image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))
  have ht : (fun g : Rˣ => g * z⁻¹) '' (coord z ⁻¹' B) = unitAffine ⁻¹' B :=
    image_preimage_eq (unitAffine ⁻¹' B) (Homeomorph.mulRight z⁻¹).surjective
  have hi : IsOpenEmbedding (unitAffine : Rˣ → R) := isOpenEmbedding_unitAffine
  have hs : (unitAffine ⁻¹' B : Set Rˣ) ⊆ K := by
    rw [← preimage_image_eq K hi.injective]
    exact preimage_mono hsub
  have hm : MeasurableEmbedding (fun g : Rˣ => g * z⁻¹) := (Homeomorph.mulRight z⁻¹).isOpenEmbedding.measurableEmbedding
  change (unitAffine ∘ (· * z⁻¹)) '' _ = B ∧ (μ.restrict _).map (unitAffine ∘ (· * z⁻¹)) = _
  rw [image_comp, ht, he, ← Measure.map_map hi.continuous.measurable (measurable_mul_const _),
    map_restrict_image_of_embedding hm,
    ht, map_mul_right_eq_self, map_restrict_subset_of_eq hi.measurableEmbedding μ ξ
      (hB.preimage hi.continuous).measurableSet hs hK, he]
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 800000 in
private theorem power_change (n : ℕ) (x : Rˣ) (μ : Measure Rˣ)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (ξ : Measure R) [ξ.IsAddHaarMeasure]
    (e : R ≃L[F] R) (hd : HasStrictFDerivAt (kpPowerChart n x) (e : R →L[F] R) 0)
    (d : ℝ≥0) (he : ξ.map e = d • ξ) :
    ∃ U V : Set Rˣ, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ BijOn (· ^ n) U V ∧
      (μ.restrict U).map (· ^ n) = d • μ.restrict V := by
  let f := kpPowerChart n x
  obtain ⟨r, hr, hball⟩ := exists_strictDerivative_ballChart ξ f e hd (kpPowerChart_zero n x)
  obtain ⟨s, hs, hKs⟩ := exists_compactOpenSubgroup_affineBall (ContinuousLinearEquiv.refl F R)
  obtain ⟨K, hKc, _⟩ := hKs s hs le_rfl
  obtain ⟨c, _, hK⟩ := unitsAffineHaar R Units.isOpenEmbedding_val K hKc μ ξ
  have hK' : (μ.restrict (K : Set Rˣ)).map unitAffine = c • ξ.restrict (unitAffine '' (K : Set Rˣ)) := by
    rw [← Subtype.range_coe (s := (K : Set Rˣ)), ← range_comp, Subtype.range_coe]
    exact hK
  let W := unitAffine '' (K : Set Rˣ)
  have hw : W ∈ 𝓝 (0 : R) := (isOpenEmbedding_unitAffine.isOpenMap _ K.isOpen).mem_nhds
    ⟨1, K.one_mem, unitAffine_one⟩
  obtain ⟨t, ht, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hw (e.continuous.continuousAt.preimage_mem_nhds (show W ∈ 𝓝 (e 0) by simpa)))
  let B := closedBall (0 : R) (min t r)
  have hB : IsOpen B := IsUltrametricDist.isOpen_closedBall _ (lt_min ht hr).ne'
  have hBW : B ⊆ W ∩ e ⁻¹' W := (closedBall_subset_closedBall (min_le_left t r)).trans hsub
  obtain ⟨hfi, hfB, hfm⟩ := hball _ (lt_min ht hr) (min_le_right t r)
  change f '' B = e '' B at hfB
  change (ξ.restrict B).map f = (ξ.map e).restrict (e '' B) at hfm
  let U := coord x ⁻¹' B
  let V := coord (x ^ n) ⁻¹' (e '' B)
  have hE := e.toHomeomorph.isOpenMap _ hB
  obtain ⟨hu, hμ⟩ := coord_haar μ ξ _ hK' x B hB (hBW.trans inter_subset_left)
  obtain ⟨hv, hν⟩ := coord_haar μ ξ _ hK' (x ^ n) (e '' B) hE
    (image_subset_iff.mpr (hBW.trans inter_subset_right))
  change (μ.restrict U).map (coord x) = c • ξ.restrict B at hμ
  change (μ.restrict V).map (coord (x ^ n)) = c • ξ.restrict (e '' B) at hν
  have hx : x ∈ U := by
    change coord x x ∈ B
    simp only [coord, mul_inv_cancel, unitAffine_one]
    exact mem_closedBall_self (lt_min ht hr).le
  refine ⟨U, V, hB.preimage (coord_open x).continuous, hx,
    hE.preimage (coord_open _).continuous, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    change coord (x ^ n) (g ^ n) ∈ e '' B
    rw [coord_power, ← hfB]
    exact mem_image_of_mem f hg
  · intro g hg l hl hgl
    apply (coord_open x).injective
    suffices (⟨coord x g, hg⟩ : B) = ⟨coord x l, hl⟩ by exact congrArg Subtype.val this
    apply hfi.injective
    change kpPowerChart n x (coord x g) = kpPowerChart n x (coord x l)
    rw [← coord_power, ← coord_power, show g ^ n = l ^ n from hgl]
  · intro g hg
    change coord (x ^ n) g ∈ e '' B at hg
    rw [← hfB, ← hu, image_image] at hg
    obtain ⟨l, hl, hlg⟩ := hg
    exact ⟨l, hl, (coord_open _).injective ((coord_power n x l).trans hlg)⟩
  · have hf : Continuous f := by unfold f kpPowerChart; fun_prop
    apply (coord_open (x ^ n)).measurableEmbedding.map_injective
    have hc : coord (x ^ n) ∘ (· ^ n) = f ∘ coord x := funext (coord_power n x)
    rw [Measure.map_map (coord_open _).continuous.measurable (show Measurable (fun g : Rˣ => g ^ n) from (continuous_id'.pow n).measurable), hc,
      ← Measure.map_map hf.measurable (coord_open x).continuous.measurable, hμ,
      Measure.map_smul, hfm, he, Measure.restrict_smul, Measure.map_smul, hν, smul_comm]
    all_goals first | exact hf.measurable.aemeasurable | exact (coord_open _).continuous.measurable.aemeasurable

end Transport

/-- On an open branch at a regular power, the pushforward density for
bi-invariant Haar is the reciprocal absolute determinant in affine coordinates. -/
def KPRegularPowerChangeStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ}, (n : F) ≠ 0 → ∀ (x : GeneralLinear r F), IsRegularSemisimple (x ^ n) →
    ∀ [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
      (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
    ∃ U V : Set (GeneralLinear r F), IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ BijOn (· ^ n) U V ∧
      (μ.restrict U).map (· ^ n) =
        (residueAbsoluteNNReal F (kpPowerLinearTerm n x).det)⁻¹ • μ.restrict V

set_option maxHeartbeats 1000000 in
theorem kpRegularPowerChange : KPRegularPowerChangeStatement := by
  intro F _ _ _ _ r n hn x hx _ _ μ _ _
  let R := Matrix (Fin r) (Fin r) F
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : Module.Finite F R := inferInstanceAs (Module.Finite F (Fin r → Fin r → F))
  let : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : NormedRing R := finiteAlgebraNormedRing F R
  let : NormedAlgebra F R := finiteAlgebraNormedAlgebra F R
  let : IsUltrametricDist R := finiteAlgebraNormedRing_ultrametric F R
  let : ProperSpace R := FiniteDimensional.proper F R
  let : MeasurableSpace R := borel R
  let : BorelSpace R := ⟨rfl⟩
  let ξ : Measure R := Measure.addHaar
  let e : R ≃L[F] R := (LinearMap.equivOfIsUnitDet (isUnit_det_kpPowerLinearTerm hn hx)).toContinuousLinearEquiv
  have he : e.toLinearEquiv.toLinearMap = kpPowerLinearTerm n x := 
    LinearMap.coe_equivOfIsUnitDet (isUnit_det_kpPowerLinearTerm hn hx)
  have heμ := map_linearEquiv_residueAbsolute F ξ e
  rw [he] at heμ
  refine power_change n x μ ξ e ?_ _ heμ
  obtain ⟨L, hL, h⟩ := chart_deriv (F := F) n x
  suffices (e : R →L[F] R) = L by rw [this]; exact hL.sub_const (1 : R)
  apply ContinuousLinearMap.ext
  intro y
  change e.toLinearEquiv.toLinearMap y = L y
  rw [he, h, kpPowerLinearTerm, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← kpLinearAdjoint_pow, linearAdjoint_apply]

end Langlands.KazhdanPatterson
