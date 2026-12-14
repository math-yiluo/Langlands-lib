import Langlands.Global.HermitianPlaneAction
import Langlands.Global.RealUnitCutoff
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Product measure on the real hyperbolic plane chart -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura Set Topology
open scoped NNReal

namespace Langlands.Global.WeilSiegel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (τ : AlgebraInvolution ℝ A)

/-- Use a unit first coordinate and its adjoint product with the second. -/
def unitPlaneChart (p : Aˣ × A) : A × A := (p.1, (↑(τ.units p.1)⁻¹ : A) * p.2)

private def planeHomeomorph : (Aˣ × A) ≃ₜ (Aˣ × A) where
  toFun p := (p.1, (↑(τ.units p.1)⁻¹ : A) * p.2)
  invFun p := (p.1, (τ.units p.1 : A) * p.2)
  left_inv p := by simp only [← mul_assoc, Units.mul_inv, one_mul]
  right_inv p := by simp only [← mul_assoc, Units.inv_mul, one_mul]
  continuous_toFun := by
    have hi : Continuous (fun y : Aˣ => (↑(τ.units y)⁻¹ : A)) := by
      simp only [← τ.units_inv, τ.units_val]
      exact τ.linear.continuous_of_finiteDimensional.comp (Units.continuous_val.comp continuous_inv)
    exact continuous_fst.prodMk ((hi.comp continuous_fst).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((τ.linear.continuous_of_finiteDimensional.comp
    (Units.continuous_val.comp continuous_fst)).mul continuous_snd)

theorem isOpenEmbedding_unitPlaneChart : IsOpenEmbedding (unitPlaneChart τ) := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact (Units.isOpenEmbedding_val.prodMap IsOpenEmbedding.id).comp (planeHomeomorph τ).isOpenEmbedding

omit [FiniteDimensional ℝ A] in
theorem mem_unitPlaneChart_image (y : Aˣ) (z : A) (s : Set (Aˣ × A)) :
    ((y : A), z) ∈ unitPlaneChart τ '' s ↔ (y, (τ.units y : A) * z) ∈ s := by
  constructor
  · rintro ⟨⟨a,u⟩, h, he⟩
    obtain ⟨rfl, rfl⟩ := show a = y ∧ (↑(τ.units a)⁻¹ : A) * u = z from
      ⟨Units.ext (congrArg Prod.fst he), congrArg Prod.snd he⟩
    rwa [← mul_assoc, Units.mul_inv, one_mul]
  · intro h
    exact ⟨_, h, by simp only [unitPlaneChart, ← mul_assoc, Units.inv_mul, one_mul]⟩

variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (dx : Measure A) [dx.IsAddHaarMeasure]

private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace

variable (hd : ∀ x : A, LinearMap.det (LinearMap.mulRight ℝ x) = LinearMap.det (LinearMap.mulLeft ℝ x))

include hd in
private theorem chart_preimage (s : Set (Aˣ × A)) (hs : MeasurableSet s) (g : Aˣ) (w : A) :
    (dx.prod dx) (unitPlaneChart τ '' ((fun p : Aˣ × A => (g * p.1, w + p.2)) ⁻¹' s)) =
      (dx.prod dx) (unitPlaneChart τ '' s) := by
  have hj := (isOpenEmbedding_unitPlaneChart τ).measurableEmbedding
  have hμ : (dx.prod dx).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hT := measurePreserving_planeAction τ hd g (dx.prod dx)
  have hms : MeasurableSet ((fun p : Aˣ × A => (g * p.1, w + p.2)) ⁻¹' s) :=
    hs.preimage ((continuous_const.mul continuous_fst).prodMk (continuous_const.add continuous_snd)).measurable
  conv_rhs => rw [← hT.measure_preimage (hj.measurableSet_image' hs).nullMeasurableSet]
  rw [Measure.prod_apply (hj.measurableSet_image' hms),
    Measure.prod_apply (hT.measurable (hj.measurableSet_image' hs))]
  refine lintegral_congr fun y => ?_
  by_cases hy : IsUnit y
  · obtain ⟨y, rfl⟩ := hy
    conv_rhs => rw [← measure_preimage_add dx ((↑(τ.units y)⁻¹ : A) * w) _]
    congr 1
    ext z
    simp only [mem_preimage, mem_unitPlaneChart_image, planeAction_apply]
    change (g * y, w + (τ.units y : A) * z) ∈ s ↔ ((↑(g * y) : A), _) ∈ unitPlaneChart τ '' s
    rw [mem_unitPlaneChart_image, τ.units_mul, Units.val_mul, mul_assoc, ← mul_assoc (↑(τ.units g) : A),
      Units.mul_inv, one_mul, mul_add, ← mul_assoc, Units.mul_inv, one_mul]
  · have hnot (z : A) (t : Set (Aˣ × A)) : (y,z) ∉ unitPlaneChart τ '' t := by
      rintro ⟨p, _, hp⟩
      exact hy ⟨p.1, congrArg Prod.fst hp⟩
    have hnot' (z : A) : planeAction τ g (y,z) ∉ unitPlaneChart τ '' s := by
      rintro ⟨p, _, hp⟩
      have he : (p.1 : A) = (g : A) * y := congrArg Prod.fst hp
      exact hy ⟨g⁻¹ * p.1, by rw [Units.val_mul, he, ← mul_assoc, Units.inv_mul, one_mul]⟩
    congr 1
    ext z
    simp only [mem_preimage, hnot, hnot']

include hd in
/-- The first coordinate carries multiplicative Haar measure, while the
adjoint product carries the original additive Haar measure. -/
theorem exists_measurePreserving_unitPlaneChart :
    ∃ dy : Measure Aˣ, dy.IsHaarMeasure ∧
      MeasurePreserving (unitPlaneChart τ) (dy.prod dx) (dx.prod dx) := by
  have hj := isOpenEmbedding_unitPlaneChart τ
  have he := hj.measurableEmbedding
  let : MeasurableSpace (Multiplicative A) := inferInstanceAs (MeasurableSpace A)
  let : BorelSpace (Multiplicative A) := inferInstanceAs (BorelSpace A)
  let da : Measure (Multiplicative A) := dx
  let : da.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts dx)
      toIsOpenPosMeasure := inferInstanceAs dx.IsOpenPosMeasure
      map_mul_left_eq_self := fun x => map_add_left_eq_self dx x.toAdd }
  let dy₀ : Measure Aˣ := haar
  let : dy₀.IsHaarMeasure := inferInstanceAs (haar (G := Aˣ)).IsHaarMeasure
  let ρ := dy₀.prod da
  let : ρ.IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  let ν : Measure (Aˣ × Multiplicative A) := (dx.prod dx).comap (unitPlaneChart τ)
  let : ν.IsHaarMeasure := by
    refine { lt_top_of_isCompact := ?_, open_pos := ?_, map_mul_left_eq_self := ?_ }
    · intro K hK
      change (dx.prod dx).comap (unitPlaneChart τ) K < ⊤
      rw [he.comap_apply]
      exact (hK.image hj.continuous).measure_lt_top
    · intro p
      ext s hs
      rw [Measure.map_apply (show Measurable (fun x => p * x) from (continuous_const.mul continuous_id').measurable) hs]
      change (dx.prod dx).comap (unitPlaneChart τ)
        ((fun z : Aˣ × A => (p.1 * z.1, p.2.toAdd + z.2)) ⁻¹' s) =
        (dx.prod dx).comap (unitPlaneChart τ) s
      rw [he.comap_apply, he.comap_apply]
      exact chart_preimage τ dx hd s hs p.1 p.2.toAdd
    · intro U hU hne
      change (dx.prod dx).comap (unitPlaneChart τ) U ≠ 0
      rw [he.comap_apply]
      exact (hj.isOpenMap _ hU).measure_ne_zero (dx.prod dx) (hne.image _)
  let c := haarScalarFactor ν ρ
  have hc : 0 < c := haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨c • dy₀, IsHaarMeasure.nnreal_smul _ hc.ne', he.measurable, ?_⟩
  have hν : (dx.prod dx).comap (unitPlaneChart τ) = c • dy₀.prod dx :=
    isMulLeftInvariant_eq_smul ν ρ
  rw [Measure.prod_smul_left, ← hν, he.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_unit_of_scalar_translations (dx.prod dx) Prod.fst measurable_fst
    (fun t => (algebraMap ℝ A t, 0)) (fun _ _ => rfl)] with p hp
  obtain ⟨y,z⟩ := p
  obtain ⟨y, rfl⟩ := show IsUnit y from hp
  exact ⟨(y, (τ.units y : A) * z), by simp only [unitPlaneChart, ← mul_assoc, Units.inv_mul, one_mul]⟩

end Langlands.Global.WeilSiegel
