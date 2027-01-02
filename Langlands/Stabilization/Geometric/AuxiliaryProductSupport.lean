import Langlands.Stabilization.Geometric.LeviFactorSpan

/-! # Projected support for products on auxiliary groups -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj Classical Pointwise

universe u

namespace Langlands.Stabilization.Geometric.GeometricTests

attribute [local instance] Component.pointTopology partTopology domainTopology

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
  (W : GlobalCentralTorus M) (V : Finset (Place F)) (i : M.Index)

/-- Support over compact sets in the component height modulo central directions. -/
def projectedSupport : Submodule ℂ (M.ComponentPoints V (M.indices V i) → ℂ) :=
  heightSupport (W.embedAt V (M.indices V i)).range
    (fun x => W.quotientHeight i (M.height V i x).toAdd)

/-- At one place, use the projection to the *global* quotient of heights. -/
def projectedFactor (v : Place F) : Submodule ℂ (M.factorPoints i v → ℂ) :=
  heightSupport (W.factorImage i v) (fun x => W.quotientHeight i (M.localHeight i v x).toAdd)

variable {W V i}

theorem singlePlaceSpan_le_projectedSupport {s : Finset V}
    {E : ∀ w : s, Submodule ℂ (M.factorPoints i w.val.val → ℂ)}
    {B : ∀ w : V, Submodule ℂ (M.factorPoints i w.val → ℂ)}
    (he : ∀ w, E w ≤ projectedFactor W i w.val.val)
    (hb : ∀ w, ∀ f ∈ B w, HasCompactSupportModulo (W.factorImage i w.val) f) :
    singlePlaceSpan s E B ≤ projectedSupport W V i := by
  have := finiteDimensional_height (M.component i).reductive
  have := (W.centralDirections i).closed_of_finiteDimensional
  let H (w : V) (x : M.factorPoints i w.val) := W.quotientHeight i (M.localHeight i w.val x).toAdd
  have hsum : (fun x => W.quotientHeight i (M.height V i x).toAdd) = sumHeight H := by
    funext x
    erw [GlobalKGroup.height_eq_sumHeight]
    unfold sumHeight
    rw [map_sum]
  rw [projectedSupport, ← W.pi_factorImage, hsum]
  apply singlePlaceSpan_le_heightSupport _ _ he hb
  · exact fun w => (W.quotientHeight i).continuous_of_finiteDimensional.comp
      (M.continuous_localHeight i w.val)
  intro w z hz x
  dsimp only [H]
  rw [map_mul, toAdd_mul, map_add, W.quotientHeight_factorImage V i w z hz, zero_add]

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
  {f : M.ComponentPoints V (M.indices V i) → ℂ} (hf : f ∈ projectedSupport W V i)

include hV hf in
theorem heightKernelSupport_of_projectedSupport :
    f ∈ Geometric.heightSupport (W.heightKernel i V) (fun x => (M.height V i x).toAdd) := by
  have := finiteDimensional_height (M.component i).reductive
  obtain ⟨s⟩ := W.heightLift_nonempty i hV
  exact s.support W i (heightSupport_of_projection
    (W.quotientHeight i).continuous_of_finiteDimensional hf)

include hV hf in
theorem compact_fibre_of_projectedSupport (a : RealCharacterDual F (M.component i).G) :
    ∃ C : Set (M.ComponentPoints V (M.indices V i)), IsCompact C ∧
      C ⊆ {x | (M.height V i x).toAdd = a} ∧
      tsupport f ∩ {x | (M.height V i x).toAdd = a} ⊆
        (W.heightKernel i V : Set (M.ComponentPoints V (M.indices V i))) * C := by
  have hH : Continuous (fun x => (M.height V i x).toAdd) := by
    simp_rw [GlobalKGroup.height_eq_sumHeight, sumHeight]
    exact continuous_finsetSum _ (fun v _ =>
      (M.continuous_localHeight i v.val).comp (continuous_apply v))
  obtain ⟨C, hc, hs⟩ := heightSupport_fibre (heightKernelSupport_of_projectedSupport hV hf) a
  let D := {x | (M.height V i x).toAdd = a}
  have hd : IsClosed D := isClosed_eq hH continuous_const
  refine ⟨C ∩ D, hc.inter_right hd, Set.inter_subset_right, ?_⟩
  · intro x hx
    obtain ⟨z, hz, y, hy, he⟩ := Set.mem_mul.mp (hs hx)
    have h1 : M.height V i z = 1 := hz.2
    have heq : (M.height V i y).toAdd = a := by
      have h := hx.2
      change (M.height V i x).toAdd = a at h
      rwa [← he, map_mul, h1, one_mul] at h
    exact Set.mem_mul.mpr ⟨z, hz, y, ⟨hy, heq⟩, he⟩

/-- Compact representatives of the support on the central height domain
in a single component. -/
private theorem projectedSupport_component
    {g : M.ComponentPoints V (M.indices V i) → ℂ} (hg : g ∈ projectedSupport W V i) :
    ∃ C : Set (W.componentDomain V i), IsCompact C ∧
      ∀ x : W.componentDomain V i, x.val ∈ tsupport g →
        ∃ y ∈ C, ∃ t : W.Points V, x.val = W.embedAt V (M.indices V i) t * y.val := by
  obtain ⟨K, hK, hs⟩ := heightSupport_fibre hg 0
  have hcl : Topology.IsClosedEmbedding (fun x : W.componentDomain V i => x.val) :=
    .subtypeVal (W.isClosed_componentDomain V i)
  refine ⟨_, hcl.isCompact_preimage hK, ?_⟩
  intro x hx
  obtain ⟨_, ⟨t, rfl⟩, y, hy, hxy⟩ := Set.mem_mul.mp
    (hs ⟨hx, (W.mem_componentDomain_iff i V x.val).mp x.property⟩)
  have ht : W.embedAt V (M.indices V i) t ∈ W.componentDomain V i := by
    change M.height V i _ ∈ W.heightImage i
    exact ⟨W.torusHeight V t, ((centralHeight W).2.1 V i t).symm⟩
  have hy' : y ∈ W.componentDomain V i := by
    rw [← (W.componentDomain V i).mul_mem_cancel_left ht, hxy]
    exact x.property
  exact ⟨⟨y, hy'⟩, hy, t, hxy.symm⟩

private theorem projectedSupport_cover {f : M.Points V → ℂ}
    (hf : ∀ k, (fun x => f ⟨M.indices V k, x⟩) ∈ projectedSupport W V k) (j : M.Indices V) :
    ∃ C : Set (W.domain V j), IsCompact C ∧
      ∀ x : W.domain V j, x.val ∈ tsupport (fun y => f ⟨j, y⟩) →
        ∃ y ∈ C, ∃ t : W.Points V, x.val = W.embedAt V j t * y.val := by
  let P (k : M.Indices V) (H : Subgroup (M.ComponentPoints V k)) :=
    ∃ C : Set H, IsCompact C ∧
      ∀ x : H, x.val ∈ tsupport (fun y => f ⟨k, y⟩) →
        ∃ y ∈ C, ∃ t : W.Points V, x.val = W.embedAt V k t * y.val
  have h : ∀ k (e : M.indices V k = j),
      P j (e ▸ W.componentDomain V k) := by
    intro k e
    subst j
    exact projectedSupport_component (hf k)
  exact h _ (M.onto V j).choose_spec

/-- The support condition of the geometric Hecke space for the restriction
of a family of single-place spans to the central height domain. -/
theorem compactSupportMod_of_projectedSupport {f : M.Points V → ℂ}
    (hf : ∀ k, (fun x => f ⟨M.indices V k, x⟩) ∈ projectedSupport W V k) :
    CompactSupportMod W V (f ∘ forgetHeight W V) := by
  choose C hC hs using projectedSupport_cover hf
  have := M.finite
  have : Finite (M.Indices V) := Finite.of_surjective _ (M.onto V)
  refine ⟨_, isCompact_iUnion (fun j => (hC j).image (continuous_sigmaMk
    (σ := fun k => ↥(W.domain V k)) (i := j))), ?_⟩
  rintro ⟨j, x⟩ hx
  have hpre : x ∈ closure (Sigma.mk j ⁻¹' Function.support (f ∘ forgetHeight W V)) :=
    (isOpenMap_sigmaMk (σ := fun k => ↥(W.domain V k)) (i := j)).preimage_closure_subset_closure_preimage hx
  have hmem : x.val ∈ tsupport (fun y => f ⟨j, y⟩) := by
    have h : Sigma.mk j ⁻¹' Function.support (f ∘ forgetHeight W V) ⊆
        (fun y : W.domain V j => y.val) ⁻¹' tsupport (fun y => f ⟨j, y⟩) :=
      fun _ h => subset_tsupport _ h
    exact closure_minimal h ((isClosed_tsupport _).preimage continuous_subtype_val) hpre
  obtain ⟨y, hy, t, he⟩ := hs j x hmem
  exact ⟨⟨j, y⟩, Set.mem_iUnion.mpr ⟨j, y, hy, rfl⟩, t,
    congrArg (Sigma.mk j : M.ComponentPoints V j → M.Points V) he⟩

theorem restrict_of_projectedSupport {ζ : W.Character} {K : ArchCompact W V}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hW : ∀ j z, W.embedAt V j z ∈ W.domain V j)
    {f : M.Points V → ℂ} (hf : f ∈ almostCompact ζ K)
    (hs : ∀ k, (fun x => f ⟨M.indices V k, x⟩) ∈ projectedSupport W V k) :
    f ∘ forgetHeight W V ∈ (hecke ζ V hV hW K).space := by
  have h : ∀ j : M.Indices V,
      (fun x => f ⟨j, x⟩) ∈ componentCentral ζ V j ⊓ K.regular j := by
    intro j
    obtain ⟨k, e⟩ := M.onto V j
    change M.indices V k = j at e
    subst j
    exact ⟨(mem_almostCompact.mp hf k).1, (mem_almostCompact.mp hf k).2.1⟩
  obtain ⟨hr, ht⟩ := ArchCompact.regular_restrict (K := K) (g := f) fun j => (h j).2
  exact ⟨fun j x z => (h j).1 x.val z, hr,
    compactSupportMod_of_projectedSupport hs, ht⟩

end Langlands.Stabilization.Geometric.GeometricTests
