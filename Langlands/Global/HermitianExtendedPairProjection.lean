import Langlands.Global.HermitianExtendedLocalPair

/-! # The joint finite projection of a Hermitian fiber -/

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

/-- The middle points inside `U` that can absorb all diagonal trace
differences on `T` by translations in `U`. -/
def blockCompensationSet (U : AddSubgroup F) (T : Set Wf) : Set F :=
  {y | y ∈ U ∧ ∀ x ∈ T, ∀ w ∈ T, finiteBlockTuple θ c b x - finiteBlockTuple θ c b w ∈
    finitePlaneLinear θ b y '' (U : Set F)}

private theorem closed_image_parameter {E f₀ : Type*} [TopologicalSpace E] [TopologicalSpace f₀]
    [T2Space f₀] (L : E → E → f₀) (h : Continuous fun p : E × E => L p.1 p.2)
    {U : Set E} (hc : IsCompact U) (d : f₀) : IsClosed {y | d ∈ L y '' U} := by
  let : CompactSpace U := isCompact_iff_compactSpace.mp hc
  have hL : Continuous (fun p : E × U => L p.1 p.2) :=
    h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have he : {y | d ∈ L y '' U} = Prod.fst '' {p : E × U | L p.1 p.2 = d} := by
    ext y
    constructor
    · rintro ⟨z,hz,h⟩
      exact ⟨(y,⟨z,hz⟩),h,rfl⟩
    · rintro ⟨⟨y,z⟩,h,rfl⟩
      exact ⟨z,z.property,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_eq hL continuous_const)

theorem isCompact_blockCompensationSet (U : AddSubgroup F) (hc : IsCompact (U : Set F))
    (T : Set Wf) : IsCompact (blockCompensationSet θ c b U T) := by
  unfold blockCompensationSet
  rw [ofPred_and]
  apply hc.inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => closed_image_parameter (fun y z => finitePlaneLinear θ b y z)
      (IsModuleTopology.continuous_bilinear_of_finite_left (finitePlaneLinear θ b)) hc _

local notation "P" => ((ι → A) × θ.realSkew × Aˣ)
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
variable {dx : Measure (ι → ℝ ⊗[ℚ] D)} {dw : Measure θ.realSkew} {dy : Measure (ℝ ⊗[ℚ] D)ˣ}
    {ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
variable [IsSimpleRing D] [Nonempty ι] (hfix : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hfix hu hθ hd in
private theorem ae_pair_subgroup
    (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (i : rationalLevels θ) (δ : Measure Wf) [δ.IsAddHaarMeasure]
    (μ : Measure F) [μ.IsAddHaarMeasure]
    (V : Set Wf) (hV : IsCompact V) (hoV : IsOpen V)
    (U : AddSubgroup F) (hc : IsCompact (U : Set F)) (ho : IsOpen (U : Set F))
    {R : Wf × F → Prop} (hr : ∀ᵐ w ∂δ.prod μ, R w) :
    ∀ᵐ v ∂ν i, v ∈ V ×ˢ (U : Set F) ×ˢ (U : Set F) → R (finiteBlockPair v) := by
  obtain ⟨𝒟,hD,hct,hb⟩ := (isTopologicalBasis_isClopen («X» := Wf)).exists_countable
  let : Countable 𝒟 := hct.to_subtype
  let T := fun t : 𝒟 => (t : Set Wf) ∩ V
  let K := fun t : 𝒟 => blockCompensationSet θ c b U (T t)
  have hall (t : 𝒟) : ∀ᵐ v ∂ν i, v ∈ T t ×ˢ K t ×ˢ (U : Set F) → R (finiteBlockPair v) := by
    by_cases hn : (T t).Nonempty
    · obtain ⟨x,hx⟩ := hn
      have ht : IsClopen (t : Set Wf) := hD t.property
      exact h.ae_local_pair e θ c b hfix hu hθ hd i δ μ U hc ho
        (isCompact_blockCompensationSet θ c b U hc (T t)) (fun _ hy => hy.1)
        x (hV.inter_left ht.1) (ht.2.inter hoV) ⟨x,hx⟩ (fun w hw _ hy => hy.2 w hw x hx) hr
    · exact ae_of_all _ fun v hv => (hn ⟨v.1,hv.1⟩).elim
  filter_upwards [ae_all_iff.mpr hall, h.ae_plane_section e θ c b hfix hu hθ hd i] with v hv hsec
  intro hU
  obtain ⟨S,hS,hL⟩ := hsec
  let q := finiteBlockTuple θ c b
  have hq : Continuous q := (continuous_finitePlaneLevelTuple θ c b).comp
    (continuous_id'.prodMk continuous_const)
  have hf : Continuous (fun x => S (q x - q v.1)) := hS.comp (hq.sub continuous_const)
  obtain ⟨t,ht,hv',hs⟩ := hb.mem_nhds_iff.mp ((ho.preimage hf).mem_nhds
    (show v.1 ∈ (fun x => S (q x - q v.1)) ⁻¹' (U : Set F) by simp))
  refine hv ⟨t,ht⟩ ⟨⟨hv',hU.1⟩,⟨hU.2.1,?_⟩,hU.2.2⟩
  intro x hx w hw
  refine ⟨S (q x - q w), ?_, hL _⟩
  have he : q x - q w = (q x - q v.1) - (q w - q v.1) := by abel
  rw [he, map_sub]
  exact U.sub_mem (hs hx.1) (hs hw.1)

include hfix hu hθ hd in
/-- The joint law of the first two finite coordinates of each normalized
plane fiber is absolutely continuous with respect to product additive Haar. -/
theorem IsNormalizedPlaneFamily.absolutelyContinuous_pair
    (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν)
    (i : rationalLevels θ) (δ : Measure Wf) [δ.IsAddHaarMeasure]
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    (ν i).map finiteBlockPair ≪ δ.prod μ := by
  have : IsFiniteMeasureOnCompacts (ν i) := h.finite_on_compacts e θ c b i
  have hm : Continuous (finiteBlockPair (ι := ι) (D := D)) := continuous_fst.prodMk continuous_snd.fst
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hS
  rw [Measure.map_apply hm.measurable hs]
  by_contra hn
  have : SigmaFinite (ν i) := by infer_instance
  have : TopologicalSpace.PseudoMetrizableSpace Xf := by infer_instance
  have : SigmaCompactSpace Xf := by infer_instance
  obtain ⟨C,hC,hc,hp⟩ := (hm.measurable hs).exists_lt_isCompact (pos_of_ne_zero hn)
  obtain ⟨V,U,hV,hoV,hU,ho,hsu⟩ := exists_extendedRectangle hc
  have he := ae_pair_subgroup e θ c b hfix hu hθ hd h i δ μ V hV hoV U hU ho
    (measure_eq_zero_iff_ae_notMem.mp hS)
  obtain ⟨v,hv,hv'⟩ := exists_mem_of_measure_ne_zero_of_ae hp.ne' (ae_restrict_of_ae he)
  exact hv' (hsu hv) (hC hv)

include hfix hu hθ hd in
/-- At any chosen diagonal index, the two regular determinants generate the
unit ideal almost everywhere on each finite fiber. -/
theorem IsNormalizedPlaneFamily.ae_isCoprime_pair_det
    (h : IsNormalizedPlaneFamily e θ c b dx dw dy ν) (i : rationalLevels θ) (j : ι) :
    ∀ᵐ v ∂ν i, IsCoprime (LinearMap.mul Af F (v.1 j)).det (LinearMap.mul Af F v.2.1).det := by
  let δ : Measure Wf := addHaar
  let μ : Measure F := addHaar
  have : δ.IsAddHaarMeasure := inferInstanceAs (addHaar (G := Wf)).IsAddHaarMeasure
  have : μ.IsAddHaarMeasure := inferInstanceAs (addHaar (G := F)).IsAddHaarMeasure
  have hac := h.absolutelyContinuous_pair e θ c b hfix hu hθ hd i δ μ
  let L := (LinearMap.mul Af F).comp ((LinearMap.proj j).comp (LinearMap.fst Af Wf F))
  let M := (LinearMap.mul Af F).comp (LinearMap.snd Af Wf F)
  have he := FiniteAdeles.ae_isCoprime_det (δ.prod μ) L M (1,0) (0,1)
    (by ext x; simp [L]) (by ext x; simp [M]) (by simp [M]) (by simp [L])
  have hm : Continuous (finiteBlockPair (ι := ι) (D := D)) := continuous_fst.prodMk continuous_snd.fst
  exact ae_of_ae_map hm.measurable.aemeasurable (he.filter_mono hac.ae_le)

end Langlands.Global.WeilSiegel
