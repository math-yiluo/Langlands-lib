import Langlands.Covering.KazhdanPatterson.KPArchEllipticPlane

/-! # Invariant measure in triangular coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal
open MeasureTheory MeasureTheory.Measure Set Topology
namespace Langlands.KazhdanPatterson.KPArchRadial

/-- Parameters of upper triangular real matrices with diagonal `u, |u|⁻¹`. -/
def ellipticFrames : Set (ℝ × ℝ) := {z | z.1 ≠ 0}
local notation "A" => ellipticFrames
local notation "P" => (ℝ × ℝ)

theorem isOpen_ellipticFrames : IsOpen ellipticFrames :=
  isOpen_ne_fun continuous_fst continuous_const

/-- Right multiplication by the frame `g`, extended linearly to the plane. -/
def frameRight (g : A) (z : P) : P :=
  (z.1 * g.val.1, z.1 * g.val.2 + z.2 * |g.val.1|⁻¹)

private theorem frameRight_preserving (g : A) : MeasurePreserving (frameRight g) := by
  have hg : g.val.1 ≠ 0 := g.property
  let d := Prod.map (fun u => u * g.val.1) (fun t => t * |g.val.1|⁻¹)
  have hd : MeasurePreserving d := by
    refine ⟨by unfold d; fun_prop, ?_⟩
    change map (Prod.map _ _) ((volume : Measure ℝ).prod volume) = volume.prod volume
    rw [← map_prod_map _ _ (by fun_prop) (by fun_prop), Real.map_volume_mul_right hg,
      Real.map_volume_mul_right (inv_ne_zero (abs_ne_zero.mpr hg)), prod_smul_left,
      prod_smul_right, smul_smul, inv_inv, abs_abs, abs_inv,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (abs_ne_zero.mpr hg),
      ENNReal.ofReal_one, one_smul]
  let shift := fun p : P => (p.1, p.1 * g.val.2 * |g.val.1| + p.2)
  have hs : MeasurePreserving shift := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun u t => u * g.val.2 * |g.val.1| + t) (by unfold Function.uncurry; fun_prop) ?_
    filter_upwards with u
    exact map_add_left_eq_self _ _
  rw [show frameRight g = d ∘ shift by
    funext z
    simp only [frameRight, d, shift, Function.comp_apply, Prod.map_apply, add_mul,
      mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hg), mul_one]]
  exact hd.comp hs

/-- The opposite multiplication makes matrix right translations into left translations. -/
def frameProduct (g z : A) : A :=
  ⟨frameRight g z.val, mul_ne_zero z.property g.property⟩

private def frameInv (g : A) : A :=
  ⟨(g.val.1⁻¹,-g.val.1⁻¹ * g.val.2 * |g.val.1|), inv_ne_zero g.property⟩

local instance frameGroup : Group A where
  mul := frameProduct
  one := ⟨(1,0), one_ne_zero⟩
  inv := frameInv
  one_mul g := by
    change frameProduct ⟨(1,0),one_ne_zero⟩ g = g
    apply Subtype.ext
    simp [frameProduct, frameRight]
  mul_one g := by
    change frameProduct g ⟨(1,0),one_ne_zero⟩ = g
    apply Subtype.ext
    simp [frameProduct, frameRight]
  mul_assoc a b c := by
    change frameProduct (frameProduct a b) c = frameProduct a (frameProduct b c)
    apply Subtype.ext
    simp only [frameProduct, frameRight, abs_mul, mul_inv_rev, Prod.mk.injEq]
    constructor <;> ring
  inv_mul_cancel g := by
    change frameProduct (frameInv g) g = ⟨(1,0),one_ne_zero⟩
    have hg : g.val.1 ≠ 0 := g.property
    apply Subtype.ext
    simp [frameProduct, frameRight, frameInv, hg]
    field_simp
    ring

local instance frameTopologicalGroup : IsTopologicalGroup A where
  continuous_mul := by
    change Continuous (fun p : A × A => frameProduct p.1 p.2)
    unfold frameProduct frameRight
    have hn (p : A × A) : |p.1.val.1| ≠ 0 := abs_ne_zero.mpr p.1.property
    fun_prop (disch := exact hn _)
  continuous_inv := by
    change Continuous frameInv
    unfold frameInv
    fun_prop (disch := exact fun x : A => x.property)

private def frameMeasure : Measure A := volume.comap (Subtype.val : A → P)

private theorem frameVolume : MeasurePreserving (Subtype.val : A → P) frameMeasure volume := by
  have hm := isOpen_ellipticFrames.measurableSet
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [frameMeasure, map_comap_subtype_coe hm, restrict_eq_self_of_ae_mem]
  exact quasiMeasurePreserving_fst.ae (show ∀ᵐ u : ℝ, u ≠ 0 by simp [ae_iff])

private theorem frameHaar : IsHaarMeasure frameMeasure := by
  have he : IsOpenEmbedding (Subtype.val : A → P) := isOpen_ellipticFrames.isOpenEmbedding_subtypeVal
  have hm := he.measurableEmbedding
  have : IsFiniteMeasureOnCompacts frameMeasure := IsFiniteMeasureOnCompacts.comap' volume he.continuous hm
  have : IsOpenPosMeasure frameMeasure := IsOpenPosMeasure.comap volume he
  suffices IsMulLeftInvariant frameMeasure from {}
  refine ⟨fun g => ?_⟩
  apply hm.map_injective
  rw [map_map he.continuous.measurable (show Measurable (fun z : A => g * z) by fun_prop),
    show Subtype.val ∘ (g * ·) = frameRight g ∘ Subtype.val from rfl,
    ← map_map (frameRight_preserving g).measurable hm.measurable,
    frameVolume.map_eq, (frameRight_preserving g).map_eq]

/-- A continuous bijective parametrization respecting frame translations determines
integration of radial functions up to a single constant. -/
theorem integral_frame_height {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] (j : A → X)
    (hj : Continuous j) (hb : Function.Bijective j)
    (hi : ∀ g : A, ∃ r : X → X, MeasurePreserving r ν ν ∧ ∀ z, j (frameProduct g z) = r (j z)) :
    ∃ c : ℝ, ∀ (f : X → ℂ) (_ : Continuous f) (φ : ℝ → ℂ) (b : ℝ), 0 < b →
      Measurable φ → (∀ z : A, 1 < ellipticHeight z.val → f (j z) = φ (b * ellipticHeight z.val)) →
      b • (∫ x, f x ∂ν) = c • ∫ u in Ioi b, φ u := by
  have : LocallyCompactSpace A := isOpen_ellipticFrames.locallyCompactSpace
  have : PolishSpace A := isOpen_ellipticFrames.polishSpace
  have : IsHaarMeasure frameMeasure := frameHaar
  have he := hj.measurable.measurableEmbedding hb.1
  let μ := ν.comap j
  have hμ : μ.map j = ν := by rw [he.map_comap, hb.2.range_eq, restrict_univ]
  have : IsFiniteMeasureOnCompacts μ := IsFiniteMeasureOnCompacts.comap' ν hj he
  have : IsMulLeftInvariant μ := by
    refine ⟨fun g => ?_⟩
    obtain ⟨r,hr,hg⟩ := hi g
    apply he.map_injective
    rw [map_map he.measurable (show Measurable (fun z : A => g * z) by fun_prop),
      show j ∘ (g * ·) = r ∘ j from funext hg, ← map_map hr.measurable he.measurable, hμ, hr.map_eq]
  have hs := isMulLeftInvariant_eq_smul μ frameMeasure
  refine ⟨(haarScalarFactor μ frameMeasure : ℝ) * (2 * volume.real (Metric.ball (0 : ℂ) 1)), ?_⟩
  intro f hf φ b hb hφ ht
  have hp : (∫ z : A, f (j z) ∂frameMeasure) = ∫ z : P, φ (b * ellipticHeight z) := by
    rw [← frameVolume.integral_comp (isOpen_ellipticFrames.isOpenEmbedding_subtypeVal.measurableEmbedding)]
    apply integral_congr_ae
    filter_upwards [frameVolume.quasiMeasurePreserving.ae one_lt_ellipticHeight_ae] with z hz
    exact ht z hz
  rw [← hμ, integral_map he.measurable.aemeasurable hf.aestronglyMeasurable]
  conv => lhs; rw [hs]
  rw [integral_smul_nnreal_measure, hp, smul_comm b, integral_ellipticHeight hb φ hφ, mul_smul (haarScalarFactor μ frameMeasure : ℝ)]
  rfl

end Langlands.KazhdanPatterson.KPArchRadial
