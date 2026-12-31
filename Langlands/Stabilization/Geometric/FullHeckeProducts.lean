import Langlands.Stabilization.Geometric.LocalHeckeEmbedding
import Langlands.Stabilization.Geometric.FullStableFibres

/-! # The unstable intersection on products of local Hecke functions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Ordinary.TestRestrictions Filter Topology
open scoped Classical CategoryTheory.MonObj Pointwise ContDiff

universe u
namespace Langlands.Stabilization.Geometric.GeometricTests
open OrbitalLift
attribute [local instance] Component.pointTopology partTopology domainTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V : Finset (Place F)} (ζ : Z.Character)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (K : ArchCompact Z V)

abbrev Factors (i : V) := ↥(localHecke ζ K i)

abbrev localProduct := domainProduct (fun i : V => pullFactor (H := Factors ζ K) Z i (localHecke ζ K i).subtype)

private theorem component_cover (f : ∀ i, Factors ζ K i) (j : G.Indices V) :
    ∃ C : Set (Z.domain V j), IsCompact C ∧
      ∀ x : Z.domain V j, (⟨j,x⟩ : Z.Domain V) ∈ tsupport (localProduct ζ K f) →
        ∃ y ∈ C, ∃ z : Z.Points V, x.val = Z.embedAt V j z * y.val := by
  choose B hB hs using fun i : V => (f i).property.2 (j i)
  refine ⟨_, (closed_domain Z V j).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_univ_pi hB), ?_⟩
  intro x hx
  have hx' : x ∈ closure (Sigma.mk j ⁻¹' Function.support (localProduct ζ K f)) :=
    (isOpenMap_sigmaMk (σ := fun k => ↥(Z.domain V k)) (i := j)).preimage_closure_subset_closure_preimage hx
  have hm (i : V) : x.val i ∈ tsupport (fun a => (f i).val ⟨j i,a⟩) := by
    have hp : Sigma.mk j ⁻¹' Function.support (localProduct ζ K f) ⊆
        (fun y : Z.domain V j => y.val i) ⁻¹' tsupport (fun a => (f i).val ⟨j i,a⟩) := by
      intro y hy
      apply subset_tsupport
      intro he
      exact hy (Finset.prod_eq_zero (Finset.mem_univ i) he)
    exact closure_minimal hp ((isClosed_tsupport _).preimage
      ((continuous_apply i).comp continuous_subtype_val)) hx'
  have h (i : V) : ∃ z : Z.LocalPoints i.val, ∃ y ∈ B i,
      rationalPoints.map ((Z.localTorus i.val).embed (j i)) z * y = x.val i := by
    obtain ⟨_,⟨z,rfl⟩,y,hy,e⟩ := Set.mem_mul.mp (hs i (hm i))
    exact ⟨z,y,hy,e⟩
  choose z y hy e using h
  have he : Z.embedAt V j z * y = x.val := funext e
  have hd : y ∈ Z.domain V j := by
    rw [← (Z.domain V j).mul_mem_cancel_left ((centralHeight Z).2.2.2 V j z), he]
    exact x.property
  exact ⟨⟨y,hd⟩, fun i _ => hy i,z,he.symm⟩

theorem localProduct_support (f : ∀ i, Factors ζ K i) :
    CompactSupportMod Z V (localProduct ζ K f) := by
  choose C hC hs using component_cover ζ K f
  have := G.finite
  have : Finite (G.Indices V) := Finite.of_surjective _ (G.onto V)
  refine ⟨_,isCompact_iUnion (fun j => (hC j).image
    (continuous_sigmaMk (σ := fun k => ↥(Z.domain V k)) (i := j))),?_⟩
  rintro ⟨j,x⟩ hx
  obtain ⟨y,hy,z,e⟩ := hs j x hx
  exact ⟨⟨j,y⟩,Set.mem_iUnion.mpr ⟨j,y,hy,rfl⟩,z,
    congrArg (Sigma.mk j : G.ComponentPoints V j → G.Points V) e⟩

theorem localProduct_mem (f : ∀ i, Factors ζ K i) :
    localProduct ζ K f ∈ (hecke ζ V hV ((centralHeight Z).2.2.2 V) K).space := by
  have he : localProduct ζ K f = ∏ i : V, pullFactor (H := Factors ζ K) Z i (localHecke ζ K i).subtype (f i) := by
    ext x
    rw [localProduct,domainProduct_apply,Finset.prod_apply]
  refine ⟨?_,?_,localProduct_support ζ K f,?_⟩
  · intro j x z
    change (∏ i : V, (f i).val ⟨j i,
      rationalPoints.map ((Z.localTorus i.val).embed (j i)) (z i) * x.val i⟩) =
      ((∏ i : V, ζ.localCharacter i.val (z i) : ℂˣ) : ℂ)⁻¹ * ∏ i : V, (f i).val ⟨j i,x.val i⟩
    rw [Units.coe_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (f i).property.1.central _ _ _
  · rw [he]
    refine Finset.prod_induction _ (SmoothOnDomain Z V) (fun _ _ => SmoothOnDomain.mul)
      ?_ (fun i _ => (f i).property.1.smooth_pull)
    exact fun _ _ => ⟨Empty,inferInstance,Empty.elim,fun _ => 1,fun i => i.elim,
      contDiff_const,Eventually.of_forall (fun _ => rfl)⟩
  · rw [he]
    refine Finset.prod_induction _ K.FiniteType (fun _ _ => ArchCompact.FiniteType.mul)
      ?_ (fun i _ => (f i).property.1.finite_pull)
    exact fun j => ⟨Submodule.span ℂ {1},Submodule.fg_span_singleton _,
      fun _ => Submodule.subset_span (Set.mem_singleton _)⟩

/-- The domain map of this product is restriction of the unrestricted tensors. -/
def heckeProducts : FullTestProducts (hecke ζ V hV ((centralHeight Z).2.2.2 V) K) (Factors ζ K) where
  r i := (localHecke ζ K i).subtype
  faithful i := (localHecke ζ K i).subtype_injective
  mem := localProduct_mem ζ hV K

variable {ζ} (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary) (P : HaarFamily Z V)

abbrev stableIntegrals := (heckeProducts ζ hV K).fibreValues frame hζ P
  (measuredPlaces K frame hζ).places.fromHecke

theorem stableIntegrals_prod (f : ∀ i, Factors ζ K i) (R : ∀ i, P.Fibre i) :
    stableIntegrals hV K frame hζ P ((heckeProducts ζ hV K).prod f) R =
      ∏ i, HaarFamily.stableSum (M := G) i (R i).x (R i).m (f i).val :=
  (heckeProducts ζ hV K).fibreValues_product frame hζ P _
    (measuredPlaces K frame hζ).places.embed_fromHecke R f

theorem stableIntegrals_independent (frame' : V → HaarFrame.{u}) :
    stableIntegrals hV K frame hζ P = stableIntegrals hV K frame' hζ P := by
  apply ProductEvaluation.ext_products (p := orbitalProduct (heckeProducts ζ hV K).r)
    (P := fun _ => True)
  intro f _
  funext R
  exact (stableIntegrals_prod hV K frame hζ P f R).trans
    (stableIntegrals_prod hV K frame' hζ P f R).symm

def unstableAt (i : V) (f : Factors ζ K i) : Prop :=
  ∀ r : P.Fibre i, HaarFamily.stableSum (M := G) i r.x r.m f.val = 0

theorem unstable_intersection (C J : ∀ i, Submodule ℂ (Factors ζ K i)) :
    twoPlaceZero (heckeProducts ζ hV K).prod C Set.univ J ⊓
      LinearMap.ker (stableIntegrals hV K frame hζ P) =
      products (heckeProducts ζ hV K).prod (fun f => AtTwo C f ∧ (∀ i, f i ∈ J i) ∧
        ∃ i, unstableAt K P i (f i)) :=
  (heckeProducts ζ hV K).twoPlaceZero_inf_fibres frame hζ P _
    (measuredPlaces K frame hζ).places.embed_fromHecke C J

end Langlands.Stabilization.Geometric.GeometricTests
