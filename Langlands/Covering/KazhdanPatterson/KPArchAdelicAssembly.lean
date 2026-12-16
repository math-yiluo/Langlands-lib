import Langlands.Covering.KazhdanPatterson.KPArchProductAction
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteSlices
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPPureArchimedeanCoverProof
import Langlands.Representation.Archimedean.FiniteCoverExponential
import Langlands.Automorphic.CuspidalL2.SiegelCover

/-! # The archimedean and finite subgroups of the adelic cover -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Filter Global RealReductive
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction

variable (K : Type) [Field K] [NumberField K] (r : ℕ)

/-- Product assembly for the linear group. -/
def linearAssembly : ProductAssembly (InfiniteAdelicGL K r) (FiniteAdelicGL K r) (AdelicGL K r) :=
  ⟨(AdelicGL.split K r).symm.toMonoidHom, (AdelicGL.split K r).symm.toHomeomorph.isProperMap,
    (AdelicGL.split K r).symm.surjective⟩

theorem linearAssembly_apply (a : InfiniteAdelicGL K r) (b : FiniteAdelicGL K r) :
    (linearAssembly K r).hom (a,b) = AdelicGL.pair K r a b := rfl

variable {K r} {n : ℕ} [NeZero n] {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "E" => D.cocycle.Extension
local notation "T" => kpPureArchimedeanSubgroup D
local notation "B" => kpFiniteAdelicCover D

/-- Projection from the purely finite subgroup onto the finite linear group. -/
def finiteProjection : B →* FiniteAdelicGL K r :=
  (AdelicGL.finite K r).toMonoidHom.comp ((p).comp (B).subtype)

theorem ofFinite_finiteProjection (b : B) :
    AdelicGL.ofFinite K r (finiteProjection D b) = p b.val := by
  have hb : AdelicGL.infinite K r (p b.val) = 1 := b.property
  change AdelicGL.pair K r 1 (AdelicGL.finite K r (p b.val)) = _
  rw [← hb, AdelicGL.pair_projections]

private theorem lift_finite {x : E} {y : FiniteAdelicGL K r} (h : p x = AdelicGL.ofFinite K r y) :
    ∃ hx : x ∈ B, finiteProjection D ⟨x,hx⟩ = y := by
  have hx : AdelicGL.infinite K r (p x) = 1 := by
    rw [h]; exact AdelicGL.infinite_pair K r 1 y
  refine ⟨hx, ?_⟩
  change AdelicGL.finite K r (p x) = y
  rw [h]; exact AdelicGL.finite_pair K r 1 y

/-- Multiplication of the two pure subgroups is a homomorphism because their
local projections have disjoint support. -/
def coverProduct : T × B →* E where
  toFun x := x.1.val * x.2.val
  map_one' := one_mul _
  map_mul' x y := by
    have hc := kpCommute_archimedean_finite D y.1.val x.2.val y.1.property x.2.property
    change (x.1.val * y.1.val) * (x.2.val * y.2.val) = _
    rw [mul_assoc, ← mul_assoc y.1.val, hc.eq, mul_assoc, ← mul_assoc x.1.val]

theorem coverProduct_onto : Function.Surjective (coverProduct D) := by
  intro x
  obtain ⟨b,hb⟩ := kpNumberFieldAdelicProjection_surjective D
    (AdelicGL.ofFinite K r (AdelicGL.finite K r (p x)))
  obtain ⟨hm,he⟩ := lift_finite D hb
  have h : x * b⁻¹ ∈ T := by
    change AdelicGL.finite K r (p (x * b⁻¹)) = 1
    change AdelicGL.finite K r (p b) = _ at he
    rw [map_mul, map_inv, map_mul, map_inv, he, mul_inv_cancel]
  exact ⟨(⟨_,h⟩,⟨b,hm⟩), inv_mul_cancel_right x b⟩

theorem coverProduct_split (a : T) (b : B) :
    AdelicGL.split K r (p (coverProduct D (a,b))) =
      (kpPureArchimedeanProjection D a, finiteProjection D b) := by
  have ha : AdelicGL.finite K r (p a.val) = 1 := a.property
  have hb : AdelicGL.infinite K r (p b.val) = 1 := b.property
  change (AdelicGL.infinite K r (p (a.val * b.val)), AdelicGL.finite K r (p (a.val * b.val))) = _
  rw [map_mul, map_mul, map_mul, ha, hb, one_mul, mul_one]
  rfl

variable [Finite A] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (ho : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hp : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include ho hp in
theorem adelicProjection_cover :
    letI := D.adelicTopology
    IsFiniteCentralCover p := by
  let := D.adelicTopology
  refine ⟨kpNumberFieldAdelicProjection_surjective D,
    kpNumberFieldAdelicProjection_isLocalHomeomorph D ho hp, ?_, ?_⟩
  · apply (Set.finite_range (inl D.cocycle)).subset
    intro y hy
    exact ⟨y.left, ((kpNumberFieldAdelicProjection_eq_one_iff D y).mp hy).symm⟩
  · intro y hy
    rw [(kpNumberFieldAdelicProjection_eq_one_iff D y).mp hy]
    exact D.cocycle.inl_mem_center y.left

include ho hp in
/-- The finite subgroup is itself a finite central cover. -/
theorem finiteProjection_cover :
    letI := D.adelicTopology
    IsFiniteCentralCover (finiteProjection D) := by
  let := D.adelicTopology
  have h := adelicProjection_cover D ho hp
  have hker (x : B) (hx : x ∈ (finiteProjection D).ker) : x.val ∈ (p).ker := by
    rw [MonoidHom.mem_ker, ← ofFinite_finiteProjection, MonoidHom.mem_ker.mp hx, map_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := h.surjective (AdelicGL.ofFinite K r y)
    obtain ⟨hm, he⟩ := lift_finite D hx
    exact ⟨⟨x,hm⟩,he⟩
  · have hc : Continuous (finiteProjection D) :=
      (AdelicGL.finite K r).continuous.comp (h.isLocalHomeomorph.continuous.comp continuous_subtype_val)
    have hop : IsOpenMap (finiteProjection D) := by
      intro U hU
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
      have he : finiteProjection D '' (Subtype.val ⁻¹' V : Set B) =
          AdelicGL.ofFinite K r ⁻¹' (p '' V) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.val, hx, (ofFinite_finiteProjection D x).symm⟩
        · rintro ⟨x, hx, he⟩
          obtain ⟨hm, hy⟩ := lift_finite D he
          exact ⟨⟨x,hm⟩,hx,hy⟩
      rw [he]
      exact (h.isLocalHomeomorph.isOpenMap V hV).preimage (AdelicGL.ofFinite K r).continuous
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    obtain ⟨U, hu, hx, hi⟩ := h.isLocalHomeomorph.isLocallyInjective x.val
    have hv : IsOpen (Subtype.val ⁻¹' U : Set B) := hu.preimage continuous_subtype_val
    refine ⟨_, hv.mem_nhds hx, _root_.Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hc.comp continuous_subtype_val) ?_ (hop.comp hv.isOpenMap_subtype_val)⟩
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply hi a.property b.property
    rw [← ofFinite_finiteProjection D a.val, ← ofFinite_finiteProjection D b.val]
    exact congrArg (AdelicGL.ofFinite K r) hab
  · apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
    exact h.finite_ker.subset (by rintro _ ⟨x,hx,rfl⟩; exact hker x hx)
  · intro x hx
    exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext
      (Subgroup.mem_center_iff.mp (h.ker_le_center (hker x hx)) y.val)

include ho hp in
theorem coverProduct_proper :
    letI := D.adelicTopology
    IsProperMap (coverProduct D) := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup ho
  have h := adelicProjection_cover D ho hp
  have := Global.adelicGL_t2Space K r
  have := h.t2Space
  have hc : Continuous (coverProduct D) :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  apply isProperMap_of_comp_of_t2 hc ((AdelicGL.split K r).continuous.comp h.isLocalHomeomorph.continuous)
  have he : ((AdelicGL.split K r).toHomeomorph ∘ p) ∘ coverProduct D =
      Prod.map (kpPureArchimedeanProjection D) (finiteProjection D) :=
    funext fun x => coverProduct_split D x.1 x.2
  rw [he]
  exact (isFiniteCentralCover_kpPureArchimedeanProjection D ho hp).isProperMap.prodMap
    (finiteProjection_cover D ho hp).isProperMap

/-- Product assembly for the cover, with the shared coefficient group retained
in each of the two factors. -/
def coverAssembly : letI := D.adelicTopology
    ProductAssembly T B E := by
  let := D.adelicTopology
  exact ⟨coverProduct D, coverProduct_proper D ho hp, coverProduct_onto D⟩

theorem coverAssembly_apply (a : T) (b : B) :
    letI := D.adelicTopology
    (coverAssembly D ho hp).hom (a,b) = a.val * b.val := rfl

theorem coverAssembly_arch (a : T) :
    letI := D.adelicTopology
    (coverAssembly D ho hp).arch a = a.val := mul_one a.val

theorem coverAssembly_finite (b : B) :
    letI := D.adelicTopology
    (coverAssembly D ho hp).finite b = b.val := one_mul b.val

end Langlands.KazhdanPatterson.KPArchRadial
