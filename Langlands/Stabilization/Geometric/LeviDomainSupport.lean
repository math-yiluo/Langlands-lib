import Langlands.Stabilization.Geometric.ComponentSupport
import Langlands.Stabilization.Geometric.CentralProjection
import Langlands.Stabilization.Geometric.CentralHeightProof
import Langlands.Stabilization.Geometric.HeckeTests

/-! # Support on the central height domain of a global Levi -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary
open scoped CategoryTheory.MonObj Pointwise Classical

universe u

namespace Langlands.Stabilization.Geometric

open GeometricTests
attribute [local instance] Component.pointTopology partTopology domainTopology

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
  (W : GlobalCentralTorus M) (V : Finset (Place F)) (i : M.Index)

namespace GlobalCentralTorus

/-- Image of the central torus in a single localized component. -/
def factorImage (w : Place F) : Subgroup (M.factorPoints i w) :=
  (rationalPoints.map ((W.localTorus w).embed ((M.localization w).index i))).range

theorem quotientHeight_factorImage (w : V) (x : M.factorPoints i w.val)
    (hx : x ∈ W.factorImage i w.val) : W.quotientHeight i (M.localHeight i w.val x).toAdd = 0 := by
  obtain ⟨z, rfl⟩ := hx
  let t : W.Points V := Pi.mulSingle w z
  have he : M.height V i (W.embedAt V (M.indices V i) t) =
      M.localHeight i w.val (rationalPoints.map ((W.localTorus w.val).embed
        ((M.localization w.val).index i)) z) := by
    change (∏ v : V, M.localHeight i v.val (rationalPoints.map
      ((W.localTorus v.val).embed ((M.localization v.val).index i)) (t v))) = _
    rw [Finset.prod_eq_single w]
    · simp [t]
    · intro v _ hv
      rw [show t v = 1 by simp [t, hv], map_one, map_one]
    simp
  rw [← he, (centralHeight W).2.1 V i t]
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨_, rfl⟩

theorem pi_factorImage :
    Subgroup.pi Set.univ (fun v : V => W.factorImage i v.val) =
      (W.embedAt V (M.indices V i)).range := by
  ext x
  constructor
  · intro hx
    choose t ht using fun v : V => hx v (Set.mem_univ v)
    exact ⟨t, funext ht⟩
  rintro ⟨t, rfl⟩ v _
  exact ⟨t v, rfl⟩

theorem isClosed_componentDomain : IsClosed (W.componentDomain V i : Set (M.ComponentPoints V (M.indices V i))) := by
  have := finiteDimensional_height (M.component i).reductive
  have hh : Continuous (fun x => (M.height V i x).toAdd) := by
    simp_rw [GlobalKGroup.height_eq_sumHeight, sumHeight]
    exact continuous_finsetSum _ (fun v _ =>
      (M.continuous_localHeight i v.val).comp (continuous_apply v))
  change IsClosed ((fun x => (M.height V i x).toAdd) ⁻¹' (W.centralDirections i : Set (RealCharacterDual F (M.component i).G)))
  exact (W.centralDirections i).closed_of_finiteDimensional.preimage hh

end GlobalCentralTorus

variable {W} {Z : GlobalCentralTorus G} (m : GlobalLeviEmbedding M G)

namespace GlobalLeviEmbedding

/-- A span of representatives in one component. The exceptional functions
satisfy the two local bounds, and all other factors have compact support
modulo the central torus. -/
def SupportedProducts (W : GlobalCentralTorus M) (g : M.ComponentPoints V (M.indices V i) → ℂ) :
    Prop :=
  ∃ (E : ∀ w : M.splittingCoordinates i (m.map i) V,
        Submodule ℂ (M.factorPoints i w.val.val → ℂ))
    (B : ∀ w : V, Submodule ℂ (M.factorPoints i w.val → ℂ)),
    (∀ w, ∀ a ∈ E w, M.SupportBoundsAt i (m.map i) w.val.val (W.factorImage i w.val.val) a) ∧
    (∀ w, ∀ b ∈ B w, HasCompactSupportModulo (W.factorImage i w.val) b) ∧
    g ∈ singlePlaceSpan (M.splittingCoordinates i (m.map i) V) E B

variable {m}

theorem SupportedProducts.heightSupport (c : m.Center Z W)
    {g : M.ComponentPoints V (M.indices V i) → ℂ} (hg : m.SupportedProducts V i W g) :
    g ∈ Geometric.heightSupport (W.embedAt V (M.indices V i)).range
      (fun x => W.quotientHeight i (M.height V i x).toAdd) := by
  have := finiteDimensional_height (M.component i).reductive
  have := (W.centralDirections i).closed_of_finiteDimensional
  obtain ⟨E, B, he, hb, hs⟩ := hg
  rw [← W.pi_factorImage]
  exact M.singlePlaceSpan_projected i (m.map i) V (W.quotientHeight i)
    (G.component (m.index i)).reductive (c.eq_zero_of_quotientHeight i)
    (fun w => W.factorImage i w.val) (W.quotientHeight_factorImage V i)
    (E := E) (B := B) he hb hs

/-- Compact representatives of the support on the central height domain
in a single component. -/
theorem SupportedProducts.component (c : m.Center Z W)
    {g : M.ComponentPoints V (M.indices V i) → ℂ} (hg : m.SupportedProducts V i W g) :
    ∃ C : Set (W.componentDomain V i), IsCompact C ∧
      ∀ x : W.componentDomain V i, x.val ∈ tsupport g →
        ∃ y ∈ C, ∃ t : W.Points V, x.val = W.embedAt V (M.indices V i) t * y.val := by
  obtain ⟨K, hK, hs⟩ := heightSupport_fibre (hg.heightSupport V i c) 0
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

private theorem cover_domain (c : m.Center Z W) {f : M.Points V → ℂ}
    (hf : ∀ k, m.SupportedProducts V k W (fun x => f ⟨M.indices V k, x⟩)) (j : M.Indices V) :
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
    exact (hf k).component V k c
  exact h _ (M.onto V j).choose_spec

/-- The support condition of the geometric Hecke space for the restriction
of a family of single-place spans to the central height domain. -/
theorem compactSupportMod_of_supportedProducts (c : m.Center Z W) {f : M.Points V → ℂ}
    (hf : ∀ k, m.SupportedProducts V k W (fun x => f ⟨M.indices V k, x⟩)) :
    CompactSupportMod W V (f ∘ forgetHeight W V) := by
  choose C hC hs using cover_domain V c hf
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

end GlobalLeviEmbedding

end Langlands.Stabilization.Geometric
