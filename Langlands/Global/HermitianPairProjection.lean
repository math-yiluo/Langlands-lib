import Langlands.Global.HermitianLocalPair

/-! # Joint absolute continuity of the first two finite coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker
variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

local notation "Xf" => (Bf × Bf × Bf)
private local instance : TotallyDisconnectedSpace Af := finiteAdeles_totallyDisconnectedSpace ℚ
private local instance : TotallyDisconnectedSpace Bf :=
  (finiteCoordinates (B := B)).symm.totallyDisconnectedSpace

local notation "Y" => (Fin r → Af)

/-- The middle points inside `U` that can absorb all diagonal trace
differences on `T` by translations in `U`. -/
def planeCompensationSet (U : AddSubgroup Bf) (T : Set Bf) : Set Bf :=
  {y | y ∈ U ∧ ∀ x ∈ T, ∀ w ∈ T, finiteDiagonalTuple σ a c x - finiteDiagonalTuple σ a c w ∈
    finitePlaneLinear σ c y '' (U : Set Bf)}

private theorem closed_image_parameter {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [T2Space F] (L : E → E → F) (h : Continuous fun p : E × E => L p.1 p.2)
    {U : Set E} (hc : IsCompact U) (d : F) : IsClosed {y | d ∈ L y '' U} := by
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

theorem isCompact_planeCompensationSet (U : AddSubgroup Bf) (hc : IsCompact (U : Set Bf))
    (T : Set Bf) : IsCompact (planeCompensationSet σ a c U T) := by
  unfold planeCompensationSet
  rw [ofPred_and]
  apply hc.inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => closed_image_parameter (fun y z => finitePlaneLinear σ c y z)
      (IsModuleTopology.continuous_bilinear_of_finite_left (finitePlaneLinear σ c)) hc _

private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

variable [IsSimpleRing B]
variable {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

set_option maxHeartbeats 1300000 in
private theorem ae_pair_subgroup
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (i : rationalLevels σ) (μ : Measure Bf) [μ.IsAddHaarMeasure]
    (U : AddSubgroup Bf) (hc : IsCompact (U : Set Bf)) (ho : IsOpen (U : Set Bf))
    {R : Bf × Bf → Prop} (hr : ∀ᵐ w ∂μ.prod μ, R w) :
    ∀ᵐ v ∂ν i, v ∈ (U : Set Bf) ×ˢ (U : Set Bf) ×ˢ (U : Set Bf) → R (finiteFramePair v) := by
  obtain ⟨D,hD,hct,hb⟩ := (isTopologicalBasis_isClopen (X := Bf)).exists_countable
  let : Countable D := hct.to_subtype
  let T := fun t : D => (t : Set Bf) ∩ (U : Set Bf)
  let K := fun t : D => planeCompensationSet σ a c U (T t)
  have hall (t : D) : ∀ᵐ v ∂ν i, v ∈ T t ×ˢ K t ×ˢ (U : Set Bf) → R (finiteFramePair v) := by
    by_cases hn : (T t).Nonempty
    · obtain ⟨x,hx⟩ := hn
      have ht : IsClopen (t : Set Bf) := hD t.property
      exact h.ae_local_pair σ a c b ha hσ hdiv i μ U hc ho
        (isCompact_planeCompensationSet σ a c U hc (T t)) (fun _ hy => hy.1)
        x (hc.inter_left ht.1) (ht.2.inter ho) ⟨x,hx⟩ (fun w hw _ hy => hy.2 w hw x hx) hr
    · exact ae_of_all _ fun v hv => (hn ⟨v.1,hv.1⟩).elim
  filter_upwards [ae_all_iff.mpr hall, h.ae_plane_section σ a c b ha hσ hdiv i] with v hv hsec
  intro hU
  obtain ⟨S,hS,hL⟩ := hsec
  let q := finiteDiagonalTuple σ a c
  have hq : Continuous q := ((IsModuleTopology.continuous_of_linearMap (traceLevelLinear σ c Af)).comp
    (continuous_finiteFrameValue σ a)).comp (continuous_id'.prodMk continuous_const)
  have hf : Continuous (fun x => S (q x - q v.1)) := hS.comp (hq.sub continuous_const)
  obtain ⟨t,ht,hv',hs⟩ := hb.mem_nhds_iff.mp ((ho.preimage hf).mem_nhds
    (show v.1 ∈ (fun x => S (q x - q v.1)) ⁻¹' (U : Set Bf) by simp))
  refine hv ⟨t,ht⟩ ⟨⟨hv',hU.1⟩,⟨hU.2.1,?_⟩,hU.2.2⟩
  intro x hx w hw
  refine ⟨S (q x - q w), ?_, hL _⟩
  have he : q x - q w = (q x - q v.1) - (q w - q v.1) := by abel
  rw [he, map_sub]
  exact U.sub_mem (hs hx.1) (hs hw.1)

/-- The joint law of the first two finite coordinates of each normalized
frame fiber is absolutely continuous with respect to product additive Haar. -/
theorem IsNormalizedFrameFamily.absolutelyContinuous_pair
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (i : rationalLevels σ) (μ : Measure Bf) [μ.IsAddHaarMeasure] :
    (ν i).map finiteFramePair ≪ μ.prod μ := by
  have : IsFiniteMeasureOnCompacts (ν i) := h.finite_on_compacts σ a c b i
  have hm : Continuous (finiteFramePair (B := B)) := continuous_fst.prodMk continuous_snd.fst
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hS
  rw [Measure.map_apply hm.measurable hs]
  by_contra hn
  have : SigmaFinite (ν i) := by infer_instance
  have : TopologicalSpace.PseudoMetrizableSpace Xf := by infer_instance
  have : SigmaCompactSpace Xf := by infer_instance
  obtain ⟨C,hC,hc,hp⟩ := (hm.measurable hs).exists_lt_isCompact (pos_of_ne_zero hn)
  obtain ⟨U,hu,ho,hsu⟩ := exists_compact_open_frame_subgroup
    ((hc.image continuous_fst).union ((hc.image continuous_snd.fst).union (hc.image continuous_snd.snd)))
  have he := ae_pair_subgroup σ a c b h ha hσ hdiv i μ U hu ho
    (measure_eq_zero_iff_ae_notMem.mp hS)
  obtain ⟨v,hv,hv'⟩ := exists_mem_of_measure_ne_zero_of_ae hp.ne' (ae_restrict_of_ae he)
  exact hv' ⟨hsu (.inl (mem_image_of_mem _ hv)), hsu (.inr (.inl (mem_image_of_mem _ hv))),
    hsu (.inr (.inr (mem_image_of_mem _ hv)))⟩ (hC hv)

set_option maxHeartbeats 850000 in
/-- The two regular determinants generate the unit ideal for almost every
frame on each normalized finite fiber. -/
theorem IsNormalizedFrameFamily.ae_isCoprime_pair_det
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (i : rationalLevels σ) :
    ∀ᵐ v ∂ν i, IsCoprime (LinearMap.mul Af Bf v.1).det (LinearMap.mul Af Bf v.2.1).det := by
  let μ : Measure Bf := addHaar
  have : μ.IsAddHaarMeasure := inferInstanceAs (addHaar (G := Bf)).IsAddHaarMeasure
  have hac := h.absolutelyContinuous_pair σ a c b ha hσ hdiv i μ
  let F := (LinearMap.mul Af Bf).comp (LinearMap.fst Af Bf Bf)
  let G := (LinearMap.mul Af Bf).comp (LinearMap.snd Af Bf Bf)
  have he := FiniteAdeles.ae_isCoprime_det (μ.prod μ) F G (1,0) (0,1)
    (by ext x; simp [F]) (by ext x; simp [G]) (by simp [G]) (by simp [F])
  have hm : Continuous (finiteFramePair (B := B)) := continuous_fst.prodMk continuous_snd.fst
  exact ae_of_ae_map hm.measurable.aemeasurable (he.filter_mono hac.ae_le)

end Langlands.Global.WeilSiegel
