import Langlands.Covering.KazhdanPatterson.KPArchimedeanOpenProductStatement
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.Covering.CentralCoverConvolutionApproximation
import Mathlib.Topology.Algebra.Group.OpenMapping

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology Langlands.Global Langlands.Covering.CentralCover
open _root_.AlgebraicGeometry Langlands.GroupScheme GeneralLinearGroupPoints
open scoped CategoryTheory.MonObj
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

private theorem open_product {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (H L : Subgroup E) (hc : IsClosed (H : Set E)) (hk : IsCompact (L : Set E))
    (hcomm : ∀ x : H, ∀ y : L, Commute x.val y.val)
    (hdis : ∀ y : L, y.val ∈ H → y.val = 1)
    (ho : ∀ᶠ x in 𝓝 (1 : E), ∃ y : L, x * y.val⁻¹ ∈ H) :
    ∃ j : H × L →* E, IsOpenEmbedding j ∧ ∀ x, j x = x.1.val * x.2.val := by
  let j : H × L →* E := {
    toFun := fun x => x.1.val * x.2.val
    map_one' := one_mul _
    map_mul' := by
      intro x y
      change (x.1.val * y.1.val) * (x.2.val * y.2.val) = _
      rw [mul_assoc, ← mul_assoc y.1.val, (hcomm y.1 x.2).eq, mul_assoc, ← mul_assoc] }
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  have hi : Function.Injective j := by
    apply (injective_iff_map_eq_one j).mpr
    rintro ⟨x, y⟩ (h : x.val * y.val = 1)
    have hy := hdis y (by rw [eq_inv_of_mul_eq_one_right h]; exact H.inv_mem x.property)
    rw [hy, mul_one] at h
    exact Prod.ext (Subtype.ext h) (Subtype.ext hy)
  have hr : IsOpen (j.range : Set E) := by
    apply j.range.isOpen_of_mem_nhds (g := 1)
    filter_upwards [ho] with x hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨(⟨_, hy⟩, y), inv_mul_cancel_right x y.val⟩
  let : CompactSpace L := isCompact_iff_compactSpace.mp hk
  let : LocallyCompactSpace j.range := hr.locallyCompactSpace
  let : SigmaCompactSpace H := hc.sigmaCompactSpace
  have hj' : Continuous j.rangeRestrict := hj.subtype_mk _
  have hro := j.rangeRestrict.isOpenMap_of_sigmaCompact j.rangeRestrict_surjective hj'
  exact ⟨j, IsOpenEmbedding.of_continuous_injective_isOpenMap hj hi
    (hr.isOpenMap_subtype_val.comp hro), fun _ => rfl⟩

/-- Multiplication identifies an open subgroup with a product after shrinking the finite level. -/
theorem kpArchimedeanOpenProduct : KPArchimedeanOpenProductStatement := by
  intro K _ _ n r _ A _ _ D _ _ hOpen hπ
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have : LocallyOfFiniteType (kpLinearScheme K r).X.hom := by
    have := (isConnectedReductive_generalLinear K (Fin r)).smooth
    infer_instance
  intro U hU
  let p := kpCoverProjection D
  let f := AdelicGroupPoints.finite K (kpLinearScheme K r)
  let i := AdelicGroupPoints.ofFinite K (kpLinearScheme K r)
  have hp := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  have := hp.t2Space
  have := hp.locallyCompactSpace
  have := hp.secondCountableTopology
  have harch (x : D.cocycle.Extension) : x ∈ kpPureArchimedeanSubgroup D ↔ f (p x) = 1 := by
    rw [← (finiteHomeomorph K r).injective.eq_iff, map_one, finiteHomeomorph_finite]
    change _ ↔ AdelicGL.finite K r (adelicEquiv K r ((adelicEquiv K r).symm _)) = 1
    rw [MulEquiv.apply_symm_apply]
    rfl
  obtain ⟨V, hV, hVU⟩ := hU.2
  obtain ⟨o, ho, hpo⟩ := hp.isCoveringMap.isLocalHomeomorph (1 : D.cocycle.Extension)
  obtain ⟨L, hL, hk, hs⟩ := exists_compactFiniteLevel_subset hp
    (inter_mem hV (o.open_source.mem_nhds ho))
  refine ⟨L, fun x hx => hVU x (hs hx).1 (hL.1 x hx), hk, hL, ?_⟩
  apply open_product _ _ _ hk
  · intro x y
    have hy := hL.1 y.val y.property
    rw [← (infiniteHomeomorph K r).injective.eq_iff, map_one, infiniteHomeomorph_infinite] at hy
    change AdelicGL.infinite K r (adelicEquiv K r ((adelicEquiv K r).symm _)) = 1 at hy
    rw [MulEquiv.apply_symm_apply] at hy
    exact kpCommute_archimedean_finite D _ _ x.property hy
  · intro y hy
    have he : p y.val = p 1 := by
      apply (AdelicGroupPoints.split K (kpLinearScheme K r)).injective
      rw [map_one, map_one]
      exact Prod.ext (hL.1 _ y.property) ((harch _).mp hy)
    apply o.injOn (hs y.property).2 ho
    exact (congrFun hpo y.val).symm.trans (he.trans (congrFun hpo 1))
  · obtain ⟨W, hW, hw⟩ := hL.2
    have hW' : p '' W ∈ 𝓝 (1 : AdelicGroupPoints K (kpLinearScheme K r)) := by
      simpa only [map_one] using hp.isCoveringMap.isOpenMap.image_mem_nhds hW
    have ht : Tendsto (fun x => i (f (p x))) (𝓝 1) (𝓝 1) :=
      (i.continuous.comp (f.continuous.comp hp.isCoveringMap.continuous)).tendsto' _ _
        (by simp [Function.comp_apply])
    filter_upwards [ht hW'] with x hx
    obtain ⟨y, hy, he : p y = i (f (p x))⟩ := hx
    have hyL : y ∈ L := hw _ hy (by
      rw [show kpCoverProjection D y = _ from he]
      exact AdelicGroupPoints.infinite_ofFinite _ _ _)
    refine ⟨⟨y, hyL⟩, (harch _).mpr ?_⟩
    change f (p (x * y⁻¹)) = 1
    rw [map_mul, map_inv, he, map_mul, map_inv,
      show f (i (f (p x))) = _ from AdelicGroupPoints.finite_ofFinite _ _ _, mul_inv_cancel]
  · have hs' : (kpPureArchimedeanSubgroup D : Set D.cocycle.Extension) =
        (fun x => f (p x)) ⁻¹' {1} := Set.ext harch
    rw [hs']
    exact isClosed_singleton.preimage (f.continuous.comp hp.isCoveringMap.continuous)

end Langlands.KazhdanPatterson
