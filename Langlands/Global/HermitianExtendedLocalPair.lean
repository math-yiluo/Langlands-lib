import Langlands.Global.HermitianExtendedScaling
import Langlands.Global.HermitianExtendedMiddle

/-! # Local absolute continuity for the diagonal block and middle coordinate -/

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

section ProductLaw
open TopologicalSpace

variable {E H Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace H]

/-- The joint distribution of a pair of observables weighted by the positive
part of the real component of a test. -/
private def weightedBlockPair (ξ : Measure Ω) (p : Ω → E × H) (f : Ω → ℂ) : Measure (E × H) :=
  (ξ.withDensity fun z => ENNReal.ofReal (f z).re).map p

variable [TopologicalSpace E] [SecondCountableTopology E] [ZeroDimensionalSpace E]
    [BorelSpace E] [TopologicalSpace H] [SecondCountableTopology H] [ZeroDimensionalSpace H]
    [BorelSpace H] {ξ : Measure Ω} {p : Ω → E × H} {f : Ω → ℂ}
    {ρ δ : Measure E} {μ : Measure H} [IsFiniteMeasure ρ]

private theorem clopen_product (η : Measure (E × H)) [IsFiniteMeasure η]
    (h : ∀ B : Set H, IsClopen B → ∃ C : ℝ≥0∞, ∀ V : Set E, IsClopen V →
      η (V ×ˢ B) = ρ V * C) : ρ univ • η = ρ.prod (η.map Prod.snd) := by
  have he (V : Set E) (B : Set H) (ha : IsClopen V) (hb : IsClopen B) :
      (ρ univ • η) (V ×ˢ B) = ρ.prod (η.map Prod.snd) (V ×ˢ B) := by
    obtain ⟨C,hC⟩ := h B hb
    rw [Measure.smul_apply, smul_eq_mul, prod_prod,
      Measure.map_apply measurable_snd hb.2.measurableSet,
      show Prod.snd ⁻¹' B = (univ : Set E) ×ˢ B by ext; simp,
      hC V ha, hC _ isClopen_univ,mul_left_comm]
  have hpi : IsPiSystem {V : Set E | IsClopen V} := fun _ ha _ hb _ => IsClopen.inter ha hb
  have hpi₂ : IsPiSystem {B : Set H | IsClopen B} := fun _ ha _ hb _ => IsClopen.inter ha hb
  have ht := (isTopologicalBasis_isClopen («X» := E)).prod (isTopologicalBasis_isClopen («X» := H))
  symm
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans ht.borel_eq_generateFrom)
    (hpi.prod hpi₂) ?_ ?_
  · rintro _ ⟨V,ha,B,hb,rfl⟩
    exact (he V B ha hb).symm
  · simpa using (he univ univ isClopen_univ isClopen_univ).symm

/-- If every clopen second-coordinate restriction leaves the first-coordinate
law proportional to `ρ`, the weighted pair has a product law after scaling. -/
private theorem weightedBlockPair_product (hp : Measurable p) (hi : Integrable f ξ) (hn : ∀ z, 0 ≤ (f z).re)
    (h : ∀ B : Set H, IsClopen B → ∃ C : ℂ, ∀ V : Set E, IsClopen V →
      (∫ z in p ⁻¹' (V ×ˢ B), f z ∂ξ) = (ρ.real V : ℂ) * C) :
    ρ univ • weightedBlockPair ξ p f = ρ.prod ((weightedBlockPair ξ p f).map Prod.snd) := by
  have he (s : Set (E × H)) (hs : MeasurableSet s) : weightedBlockPair ξ p f s =
      ENNReal.ofReal (∫ z in p ⁻¹' s, f z ∂ξ).re := by
    rw [weightedBlockPair, Measure.map_apply hp hs,withDensity_apply _ (hp hs),
      ← show (∫ z in p ⁻¹' s, (f z).re ∂ξ) = (∫ z in p ⁻¹' s, f z ∂ξ).re from integral_re hi.integrableOn]
    exact (ofReal_integral_eq_lintegral_ofReal hi.re.integrableOn (ae_of_all _ hn)).symm
  let : IsFiniteMeasure (weightedBlockPair ξ p f) := ⟨by rw [he _ .univ]; exact ENNReal.ofReal_lt_top⟩
  apply clopen_product
  intro B hb
  obtain ⟨C,hC⟩ := h B hb
  refine ⟨ENNReal.ofReal C.re, fun V ha => ?_⟩
  rw [he _ (ha.2.measurableSet.prod hb.2.measurableSet),hC V ha,Complex.re_ofReal_mul,
    ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ρ V)]

/-- Transfer a product almost-everywhere property to points of positive
weight, using absolute continuity of the unweighted second marginal. -/
private theorem ae_of_weightedBlockPair [SFinite μ] (hp : Measurable p) (hi : Integrable f ξ)
    (hn : ∀ z, 0 ≤ (f z).re) (hρ : ρ univ ≠ 0) (hρμ : ρ ≪ δ)
    (hac : ξ.map (Prod.snd ∘ p) ≪ μ)
    (h : ∀ B : Set H, IsClopen B → ∃ C : ℂ, ∀ V : Set E, IsClopen V →
      (∫ z in p ⁻¹' (V ×ˢ B), f z ∂ξ) = (ρ.real V : ℂ) * C)
    {P : E × H → Prop} (hP : ∀ᵐ w ∂δ.prod μ, P w) :
    ∀ᵐ z ∂ξ, 0 < (f z).re → P (p z) := by
  have hs : (weightedBlockPair ξ p f).map Prod.snd ≪ μ := by
    rw [weightedBlockPair, Measure.map_map measurable_snd hp]
    exact ((withDensity_absolutelyContinuous _ _).map (measurable_snd.comp hp)).trans hac
  have ha : weightedBlockPair ξ p f ≪ δ.prod μ := by
    apply (absolutelyContinuous_smul hρ).trans
    rw [weightedBlockPair_product hp hi hn h]
    exact hρμ.prod hs
  have he := ae_of_ae_map (μ := ξ.withDensity fun z => ENNReal.ofReal (f z).re)
    hp.aemeasurable (hP.filter_mono ha.ae_le)
  rw [ae_withDensity_iff' (f := fun z => ENNReal.ofReal (f z).re) hi.re.aemeasurable.ennreal_ofReal] at he
  exact he.mono fun z hz hpos => hz (ENNReal.ofReal_pos.mpr hpos).ne'

end ProductLaw

local notation "P" => ((ι → A) × θ.realSkew × Aˣ)
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
variable {dx : Measure (ι → ℝ ⊗[ℚ] D)} {dw : Measure θ.realSkew} {dy : Measure (ℝ ⊗[ℚ] D)ˣ}
    {ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace

/-- The finite diagonal block and first hyperbolic coordinate. -/
def finiteBlockPair (v : Xf) : Wf × F := (v.1,v.2.1)

variable [IsSimpleRing D] [Nonempty ι] (hfix : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hfix hu hθ hd in
private theorem ae_pair_weight {ξ : Measure Z} {m : ℂ}
    (hl : IsPlaneKernelLimit e θ c b ξ m)
    (δ : Measure Wf) [δ.IsAddHaarMeasure]
    (μ : Measure F) [μ.IsAddHaarMeasure] (hac : ξ.map (fun z => z.2.2.1) ≪ μ)
    (U : AddSubgroup F) (hc : IsCompact (U : Set F)) (ho : IsOpen (U : Set F))
    {K : Set F} (hk : IsCompact K) (hs : K ⊆ U)
    (x₀ : Wf) {T : Set Wf} (ht : IsCompact T) (hto : IsOpen T) (htn : T.Nonempty)
    (h : ∀ x ∈ T, ∀ y ∈ K, finiteBlockTuple θ c b x - finiteBlockTuple θ c b x₀ ∈
      finitePlaneLinear θ b y '' (U : Set F)) (φ : SchwartzMap X ℂ) (hφ : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ (φ x).re) {R : Wf × F → Prop} (hr : ∀ᵐ w ∂δ.prod μ, R w) :
    ∀ᵐ z ∂ξ, 0 < (extendedRectangleTest T K U φ z).re → R (finiteBlockPair z.2) := by
  let p := fun z : Z => finiteBlockPair z.2
  have hp : Measurable p := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hi := (hl.integral_extendedRectangle e θ c b hfix hu hθ hd ht hto U hc ho hk hs φ hφ).1
  have hnn (z : Z) : 0 ≤ (extendedRectangleTest T K U φ z).re := by
    unfold extendedRectangleTest compactOpenPlaneTest
    rw [indicator_apply]
    split
    · exact hn z.1
    · exact le_rfl
  have : IsFiniteMeasure (δ.restrict T) := ⟨by rw [restrict_apply_univ]; exact ht.measure_lt_top⟩
  refine ae_of_weightedBlockPair (ρ := δ.restrict T) hp hi hnn ?_ absolutelyContinuous_restrict hac ?_ hr
  · rw [restrict_apply_univ]
    exact (hto.measure_pos δ htn).ne'
  intro V hv
  have hvk : IsCompact (V ∩ K) := hk.inter_left hv.1
  obtain ⟨C,hC⟩ := hl.scale_extendedRectangle e θ c b hfix δ μ U hu hθ hd hc ho hvk
    (fun _ hy => hs hy.2) x₀ T (fun x hx y hy => h x hx y hy.2) φ hφ
  refine ⟨C, fun W hw => ?_⟩
  have he : (p ⁻¹' (W ×ˢ V)).indicator (extendedRectangleTest T K U φ) =
      extendedRectangleTest (W ∩ T) (V ∩ K) U φ := by
    funext z
    simp only [extendedRectangleTest, compactOpenPlaneTest, p, finiteBlockPair,
      indicator_apply,mem_inter_iff, mem_preimage,mem_prod]
    simp only [← ite_and,and_assoc,and_left_comm,and_comm]
  rw [← integral_indicator (hp (hw.2.measurableSet.prod hv.2.measurableSet)), he,
    hC _ inter_subset_right (ht.inter_left hw.1) (hw.2.inter hto),measureReal_def,
    measureReal_def,restrict_apply hw.2.measurableSet]

include hfix hu hθ hd in
/-- On a rectangle admitting compensation by the last coordinate, every
Haar-almost-everywhere pair property holds on every normalized finite fiber
up to a null set. -/
theorem IsNormalizedPlaneFamily.ae_local_pair
    (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (i : rationalLevels θ) (δ : Measure Wf) [δ.IsAddHaarMeasure]
    (μ : Measure F) [μ.IsAddHaarMeasure]
    (U : AddSubgroup F) (hc : IsCompact (U : Set F)) (ho : IsOpen (U : Set F))
    {K : Set F} (hk : IsCompact K) (hs : K ⊆ U)
    (x₀ : Wf) {T : Set Wf} (ht : IsCompact T) (hto : IsOpen T) (htn : T.Nonempty)
    (hcomp : ∀ x ∈ T, ∀ y ∈ K, finiteBlockTuple θ c b x - finiteBlockTuple θ c b x₀ ∈
      finitePlaneLinear θ b y '' (U : Set F))
    {R : Wf × F → Prop} (hr : ∀ᵐ w ∂δ.prod μ, R w) :
    ∀ᵐ v ∂ν i, v ∈ T ×ˢ K ×ˢ (U : Set F) → R (finiteBlockPair v) := by
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  have hfin (j : rationalLevels θ) : IsFiniteMeasureOnCompacts (ν j) := h.finite_on_compacts e θ c b j
  let ξ := adelicPlaneMeasure θ c dx dw dy ν (fun _ => 1)
  have hac : ξ.map (fun z => z.2.2.1) ≪ μ := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hms hz
    rw [Measure.map_apply (show Measurable (fun z : Z => z.2.2.1) from measurable_fst.comp (measurable_snd.comp measurable_snd)) hms,
      measure_eq_zero_iff_ae_notMem]
    simp only [ξ,adelicPlaneMeasure, ENNReal.ofReal_one,one_smul,Measure.ae_sum_iff]
    intro j
    have hm : Measurable (finitePlaneMiddle (ι := ι) (D := D)) := measurable_fst.comp measurable_snd
    have hj := h.absolutelyContinuous_middle e θ c b hfix hu hθ hd j μ hz
    rw [Measure.map_apply hm hms,measure_eq_zero_iff_ae_notMem] at hj
    exact Measure.quasiMeasurePreserving_snd.ae hj
  have hl := h.kernelLimit e θ c b hfix hu hθ hd (m := 1) zero_le_one
  let y : P := (0,0,1)
  obtain ⟨g,-,hg,hg',hn,hg1⟩ := exists_contDiff_tsupport_subset (E := X) (s := Set.univ)
    (x := realPlaneChart θ c i y) (n := ⊤) Filter.univ_mem
  have hg'' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg.comp_left rfl
  let φ : SchwartzMap X ℂ := hg''.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg')
  have he := ae_pair_weight e θ c b hfix hu hθ hd hl δ μ hac U hc ho hk hs x₀ ht hto htn hcomp φ hg''
    (fun x => (hn (Set.mem_range_self x)).1) hr
  simp only [adelicPlaneMeasure, ENNReal.ofReal_one,one_smul,Measure.ae_sum_iff] at he
  let O := {x | 0 < g x}
  have ho : IsOpen O := isOpen_lt continuous_const hg'.continuous
  have hpos : realPlaneMeasure θ c dx dw dy i O ≠ 0 := by
    rw [realPlaneMeasure,Measure.map_apply (continuous_realPlaneChart θ c i).measurable ho.measurableSet]
    exact ((ho.preimage (continuous_realPlaneChart θ c i)).measure_pos _
      ⟨y, show 0 < g (realPlaneChart θ c i y) by rw [hg1]; norm_num⟩).ne'
  obtain ⟨v,hv,hv'⟩ := exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (he i)))
  filter_upwards [hv'] with w hw
  intro hw'
  apply hw
  rw [extendedRectangleTest, compactOpenPlaneTest, indicator_of_mem
    (show (v,w) ∈ Prod.snd ⁻¹' (T ×ˢ K ×ˢ (U : Set F)) from hw')]
  exact hv

end Langlands.Global.WeilSiegel
