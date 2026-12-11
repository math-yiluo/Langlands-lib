import Langlands.Shimura.Unitary.SimilitudeLocalExponentialHaar

/-! # Products and Haar measure in a local similitude exponential chart -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

section Chart

variable {F A : Type*} [NontriviallyNormedField F] [NormedRing A] [NormedAlgebra F A]
  [IsUltrametricDist A] (σ : AlgebraInvolution F A)
  {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

local notation "L" => σ.similitudeLieAlgebra
local notation "D" => closedBall (0 : L) r
local notation "K" => σ.normSimilitudeCongruence hr.le hr₁

variable (e : closedBall (0 : σ.similitudeLieAlgebra) r ≃ₜ σ.normSimilitudeCongruence hr.le hr₁)

/-- The image in the similitude group of the part of `U` in the Lie chart. -/
def similitudeLieChartImage (U : Set L) : Set σ.similitudes :=
  Subtype.val '' (e '' (Subtype.val ⁻¹' U))

theorem isOpen_similitudeLieChartImage {U : Set L} (hU : IsOpen U) :
    IsOpen (σ.similitudeLieChartImage hr hr₁ e U) :=
  (σ.isOpen_normSimilitudeCongruence hr hr₁).isOpenMap_subtype_val _
    (e.isOpenMap _ (hU.preimage continuous_subtype_val))

variable [MeasurableSpace σ.similitudeLieAlgebra] [BorelSpace σ.similitudeLieAlgebra]
  [MeasurableSpace σ.similitudes] [BorelSpace σ.similitudes]

/-- The chart's Haar proportionality holds on each measurable subset of the Lie ball. -/
theorem measure_similitudeLieChartImage
    (μ : Measure L) (μG : Measure σ.similitudes) (c : ℝ≥0)
    (hc : μG.comap (K).subtype = c • σ.similitudeHaarInChart e μ)
    {U : Set L} (hU : MeasurableSet U) (hUD : U ⊆ D) :
    μG (σ.similitudeLieChartImage hr hr₁ e U) = c * μ U := by
  have hK : MeasurableEmbedding ((K).subtype : K → σ.similitudes) :=
    MeasurableEmbedding.subtype_coe (σ.isOpen_normSimilitudeCongruence hr hr₁).measurableSet
  have hD : MeasurableEmbedding (Subtype.val : D → L) :=
    MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hUm : MeasurableSet ((Subtype.val : D → L) ⁻¹' U) := hD.measurable hU
  change μG ((K).subtype '' (e '' ((Subtype.val : D → L) ⁻¹' U))) = _
  rw [← hK.comap_apply, hc, Measure.smul_apply, similitudeHaarInChart, map_apply,
    e.injective.preimage_image, hD.comap_apply]
  · rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hUD]
    rfl
  · exact e.continuous.measurable
  · exact e.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hUm

end Chart

section ChartProduct

variable {F A : Type*} [NontriviallyNormedField F] [CharZero F] [NormedRing A]
  [NormedAlgebra F A] [IsUltrametricDist A] [Nontrivial A] [CompleteSpace A]
  (σ : AlgebraInvolution F A) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

local notation "L" => σ.similitudeLieAlgebra
local notation "D" => closedBall (0 : L) r
local notation "K" => σ.normSimilitudeCongruence hr.le hr₁

variable (e : closedBall (0 : σ.similitudeLieAlgebra) r ≃ₜ σ.normSimilitudeCongruence hr.le hr₁)
  (he : ∀ x, (σ.underlyingUnit (e x).val : A) =
    NormedSpace.exp ((x.val : σ.similitudeLieAlgebra) : A))

include he

/-- The chart takes a sum of two commuting vectors to the product of their exponentials. -/
theorem similitudeLieChartPoint_add (x y z : D)
    (hz : z.val = x.val + y.val) (hxy : Commute ((x.val : L) : A) ((y.val : L) : A))
    (hconv : closedBall (0 : A) r ⊆ eball 0 (NormedSpace.expSeries F A).radius) :
    (e z).val = (e x).val * (e y).val := by
  apply σ.underlyingUnit_injective (algebraMap F A).injective
  apply Units.ext
  rw [_root_.map_mul, Units.val_mul, he, he, he, hz]
  exact NormedSpace.exp_add_of_commute_of_mem_ball hxy (hconv x.property) (hconv y.property)

/-- The chart takes a sum of pointwise commuting subsets of the Lie ball to a product. -/
theorem similitudeLieChartImage_add {U V : Set L} (hU : U ⊆ D) (hV : V ⊆ D)
    (hcomm : ∀ x ∈ U, ∀ y ∈ V, Commute (x : A) (y : A))
    (hconv : closedBall (0 : A) r ⊆ eball 0 (NormedSpace.expSeries F A).radius) :
    σ.similitudeLieChartImage hr hr₁ e (U + V) =
      σ.similitudeLieChartImage hr hr₁ e U * σ.similitudeLieChartImage hr hr₁ e V := by
  let : IsUltrametricDist L := IsUltrametricDist.subtype (· ∈ L)
  have hadd {x y : L} (hx : x ∈ U) (hy : y ∈ V) : x + y ∈ D := by
    simp only [mem_closedBall, dist_zero_right]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by simpa only [mem_closedBall, dist_zero_right] using hU hx)
        (by simpa only [mem_closedBall, dist_zero_right] using hV hy))
  simp only [similitudeLieChartImage, Set.image_image]
  ext g
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp hz
    let xD : D := ⟨x, hU hx⟩
    let yD : D := ⟨y, hV hy⟩
    exact Set.mem_mul.mpr ⟨_, ⟨xD, hx, rfl⟩, _, ⟨yD, hy, rfl⟩,
      (σ.similitudeLieChartPoint_add hr hr₁ e he xD yD z hxy.symm (hcomm x hx y hy) hconv).symm⟩
  · rintro hg
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := Set.mem_mul.mp hg
    let z : D := ⟨x.val + y.val, hadd hx hy⟩
    exact ⟨z, Set.add_mem_add hx hy,
      σ.similitudeLieChartPoint_add hr hr₁ e he x y z rfl (hcomm _ hx _ hy) hconv⟩

/-- A commuting additive subgroup in the Lie chart gives an injective section of
a homomorphism when the restriction of the chart has trivial kernel. -/
theorem injOn_similitudeLieChartImage_of_trivial_ker {T : Type*} [Group T]
    (f : σ.similitudes →* T) (U : AddSubgroup L) (hU : (U : Set L) ⊆ D)
    (hcomm : ∀ x ∈ U, ∀ y ∈ U, Commute (x : A) (y : A))
    (hconv : closedBall (0 : A) r ⊆ eball 0 (NormedSpace.expSeries F A).radius)
    (hker : ∀ x : D, x.val ∈ U → f (e x).val = 1 → x.val = 0) :
    InjOn f (σ.similitudeLieChartImage hr hr₁ e U) := by
  simp only [similitudeLieChartImage, Set.image_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have hsub : x.val - y.val ∈ U := U.sub_mem hx hy
  let w : D := ⟨x.val - y.val, hU hsub⟩
  have hw : f (e w).val * f (e y).val = f (e y).val := by
    rw [← _root_.map_mul, ← σ.similitudeLieChartPoint_add hr hr₁ e he w y x
      (sub_add_cancel _ _).symm (hcomm _ hsub _ hy) hconv, hxy]
  have hwker : f (e w).val = 1 := mul_right_cancel (hw.trans (one_mul _).symm)
  have hxy' : x = y := Subtype.ext (sub_eq_zero.mp (hker w hsub hwker))
  rw [hxy']

end ChartProduct

end Langlands.Shimura.AlgebraInvolution
