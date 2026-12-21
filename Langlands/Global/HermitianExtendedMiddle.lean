import Langlands.Global.HermitianExtendedRectangle
import Langlands.Global.HermitianPlaneSection

/-! # The middle projection of a finite Hermitian fiber -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
open Filter _root_.Topology
variable {r : ℕ}
variable (θ : AlgebraInvolution ℚ D) (c : ι → D) (b : Basis (Fin r) ℚ (rationalLevels θ))
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TotallyDisconnectedSpace Af := finiteAdeles_totallyDisconnectedSpace ℚ
private local instance : TotallyDisconnectedSpace F :=
  (planeCoefficientCoordinates (D := D) Af).symm.totallyDisconnectedSpace
local notation "Y" => (Fin r → Af)
local notation "Wf" => (ι → F)
local notation "Q" => adelicPlanePhase θ c
local notation "μ₀" => planeHaar e

/-- A common compact open subgroup for the hyperbolic pair and an independent
compact open set for the diagonal block. -/
theorem exists_extendedRectangle {S : Set Xf} (hS : IsCompact S) :
    ∃ (T : Set Wf) (U : AddSubgroup F), IsCompact T ∧ IsOpen T ∧
      IsCompact (U : Set F) ∧ IsOpen (U : Set F) ∧ S ⊆ T ×ˢ (U : Set F) ×ˢ (U : Set F) := by
  obtain ⟨V,hV,ho,hs⟩ := exists_compact_open_plane_subgroup hS
  obtain ⟨U,hu,huo,hu'⟩ := exists_compact_open_frame_subgroup
    ((hS.image continuous_snd.fst).union (hS.image continuous_snd.snd))
  exact ⟨Prod.fst '' (V : Set Xf),U,hV.image continuous_fst,isOpenMap_fst _ ho,hu,huo,
    fun x hx => ⟨mem_image_of_mem _ (hs hx),hu' (.inl ⟨x,hx,rfl⟩),hu' (.inr ⟨x,hx,rfl⟩)⟩⟩

/-- Projection of a finite frame onto the first coordinate in its hyperbolic plane. -/
def finitePlaneMiddle (z : Xf) : F := z.2.1

private theorem middle_of_box_null (ν : Measure Xf) [IsFiniteMeasureOnCompacts ν]
    (μ : Measure F) (h : ∀ T : Set Wf, IsCompact T → IsOpen T → ∀ U : AddSubgroup F, IsCompact (U : Set F) → IsOpen (U : Set F) →
      ∀ K : Set F, IsCompact K → K ⊆ U → μ K = 0 → ν (T ×ˢ K ×ˢ (U : Set F)) = 0) :
    ν.map finitePlaneMiddle ≪ μ := by
  apply AbsolutelyContinuous.mk
  intro S hs hS
  have hm : Continuous (finitePlaneMiddle (ι := ι) (D := D)) := continuous_snd.fst
  rw [Measure.map_apply hm.measurable hs]
  by_contra hn
  have : SigmaFinite ν := by infer_instance
  have : TopologicalSpace.PseudoMetrizableSpace Xf := by infer_instance
  have : SigmaCompactSpace Xf := by infer_instance
  obtain ⟨C,hC,hc,hp⟩ := (hm.measurable hs).exists_lt_isCompact (pos_of_ne_zero hn)
  obtain ⟨T,U,ht,hto,hu,ho,hsu⟩ := exists_extendedRectangle hc
  have hz := h T ht hto U hu ho _ (hc.image hm) (fun _ hx => by
    obtain ⟨x,hx,rfl⟩ := hx
    exact (hsu hx).2.1) (measure_mono_null (image_subset_iff.mpr hC) hS)
  refine hp.ne' (measure_mono_null ?_ hz)
  intro x hx
  exact ⟨(hsu hx).1, mem_image_of_mem _ hx, (hsu hx).2.2⟩

private theorem haar_null_middle (μ : Measure F) [μ.IsAddHaarMeasure] {K : Set F}
    (hK : μ K = 0) : ∀ᵐ z ∂μ₀, z.2.2.1 ∉ K := by
  let dx : Measure X := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := X)).IsAddHaarMeasure
  let δ : Measure Wf := addHaar
  let : δ.IsAddHaarMeasure := inferInstanceAs (addHaar (G := Wf)).IsAddHaarMeasure
  let ρ := dx.prod (δ.prod (μ.prod μ))
  let : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (δ.prod (μ.prod μ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ρ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [isAddLeftInvariant_eq_smul μ₀ ρ]
  apply ae_smul_measure
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.mp hK)))

local notation "P" => ((ι → A) × θ.realSkew × Aˣ)
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
variable {dx : Measure (ι → ℝ ⊗[ℚ] D)} {dw : Measure θ.realSkew} {dy : Measure (ℝ ⊗[ℚ] D)ˣ}
    {ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

private theorem finite_null_of_test (i : rationalLevels θ) [SFinite (ν i)]
    (S : Set Xf) (hs : MeasurableSet S)
    (h : ∀ φ : SchwartzMap X ℂ, HasCompactSupport φ →
      let f := compactOpenPlaneTest S φ
      Integrable f (adelicPlaneMeasure θ c dx dw dy ν (fun _ => 1)) ∧
      (∫ z, f z ∂adelicPlaneMeasure θ c dx dw dy ν (fun _ => 1)) = 0) : ν i S = 0 := by
  let y : P := (0,0,1)
  obtain ⟨g,-,hg,hg',hn,hg1⟩ := exists_contDiff_tsupport_subset (E := X) (s := Set.univ)
    (x := realPlaneChart θ c i y) (n := ⊤) Filter.univ_mem
  have hg'' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg.comp_left rfl
  let φ : SchwartzMap X ℂ := hg''.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg')
  let f := compactOpenPlaneTest S φ
  let ξ := adelicPlaneMeasure θ c dx dw dy ν (fun _ => 1)
  obtain ⟨hi,he⟩ := h φ hg''
  have hnn : 0 ≤ fun z => (f z).re := by
    intro z
    change 0 ≤ (f z).re
    by_cases hz : z.2 ∈ S
    · unfold f
      rw [compactOpenPlaneTest, indicator_of_mem (show z ∈ Prod.snd ⁻¹' S from hz)]
      exact (hn (Set.mem_range_self z.1)).1
    · simp [f,compactOpenPlaneTest,hz]
  have he' : (fun z => (f z).re) =ᵐ[ξ] 0 := (integral_eq_zero_iff_of_nonneg hnn hi.re).mp (by
    exact (integral_re hi).trans (congrArg Complex.re he))
  let O := {x | 0 < g x}
  have ho : IsOpen O := isOpen_lt continuous_const hg'.continuous
  have hpos : realPlaneMeasure θ c dx dw dy i O ≠ 0 := by
    rw [realPlaneMeasure,Measure.map_apply (continuous_realPlaneChart θ c i).measurable ho.measurableSet]
    exact ((ho.preimage (continuous_realPlaneChart θ c i)).measure_pos _
      ⟨y, show 0 < g (realPlaneChart θ c i y) by rw [hg1]; norm_num⟩).ne'
  have hz : ξ (O ×ˢ S) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [he'] with z hz
    intro hm
    change (f z).re = 0 at hz
    unfold f at hz
    rw [compactOpenPlaneTest,indicator_of_mem (show z ∈ Prod.snd ⁻¹' S from hm.2)] at hz
    exact (show 0 < g z.1 from hm.1).ne' hz
  simp only [ξ,adelicPlaneMeasure,ENNReal.ofReal_one,one_smul,Measure.sum_apply _
    (ho.measurableSet.prod hs),ENNReal.tsum_eq_zero] at hz
  specialize hz i
  rw [Measure.prod_prod] at hz
  exact (mul_eq_zero.mp hz).resolve_left hpos

variable [IsSimpleRing D] [Nonempty ι] (hfix : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hfix hu hθ hd in
/-- The middle projection of each normalized finite fiber is absolutely
continuous with respect to additive Haar measure. -/
theorem IsNormalizedPlaneFamily.absolutelyContinuous_middle
    (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν) (i : rationalLevels θ)
    (μ : Measure F) [μ.IsAddHaarMeasure] : (ν i).map finitePlaneMiddle ≪ μ := by
  have : IsFiniteMeasureOnCompacts (ν i) := h.finite_on_compacts e θ c b i
  have hl := h.kernelLimit e θ c b hfix hu hθ hd (m := 1) zero_le_one
  apply middle_of_box_null
  intro T ht hto U hc ho K hk hs hK
  refine finite_null_of_test θ c (dx := dx) (dw := dw) (dy := dy) (ν := ν) i _
    (ht.measurableSet.prod (hk.measurableSet.prod hc.measurableSet)) ?_
  intro φ hφ
  obtain ⟨hi,he⟩ := hl.integral_extendedRectangle e θ c b hfix hu hθ hd ht hto U hc ho hk hs φ hφ
  refine ⟨hi,he.trans ?_⟩
  have hz : extendedRectangleTest T K U φ =ᵐ[μ₀] 0 := by
    filter_upwards [haar_null_middle e μ hK] with z hz
    simp [extendedRectangleTest,compactOpenPlaneTest,hz]
  have hm (t : symmetricFrequency θ) : planePhaseIntegral e θ c (extendedRectangleTest T K U φ) t = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with z hz using by simp [hz]
  change _ * ((∫ z, extendedRectangleTest T K U φ z ∂μ₀) +
    ∑' t, planePhaseIntegral e θ c (extendedRectangleTest T K U φ) t) = 0
  simp [integral_eq_zero_of_ae hz,hm]

include hfix hu hθ hd in
/-- Almost every middle coordinate allows arbitrary changes of the finite
trace coordinates by a continuous linear change of the last coordinate. -/
theorem IsNormalizedPlaneFamily.ae_plane_section
    (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν) (i : rationalLevels θ) :
    ∀ᵐ x ∂ν i, ∃ S : Y →ₗ[Af] F, Continuous S ∧
      ∀ v, finitePlaneLinear θ b x.2.1 (S v) = v := by
  let μ : Measure F := addHaar
  have : μ.IsAddHaarMeasure := inferInstanceAs (addHaar (G := F)).IsAddHaarMeasure
  have hac := h.absolutelyContinuous_middle e θ c b hfix hu hθ hd i μ
  have hm : Measurable (finitePlaneMiddle (ι := ι) (D := D)) := measurable_fst.comp measurable_snd
  have he := (ae_finitePlaneLinear_section θ b hθ hd μ).filter_mono hac.ae_le
  filter_upwards [ae_of_ae_map hm.aemeasurable he] with x hx
  obtain ⟨S,hS⟩ := hx
  exact ⟨S,IsModuleTopology.continuous_of_linearMap S,hS⟩

end Langlands.Global.WeilSiegel
