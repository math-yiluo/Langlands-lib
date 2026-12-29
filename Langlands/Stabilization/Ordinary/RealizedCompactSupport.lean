import Langlands.Stabilization.Ordinary.RealizedTests
import Langlands.Stabilization.Geometric.LeviOrbitProduct

/-! # Compact support modulo the centre for realized ordinary transfer tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.Ordinary.RealizedTests

open GeometricTests LocalLabels
attribute [local instance] Component.pointTopology component_group partTopology domainTopology

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {V : Finset (Place F)}

private theorem closed_central_image (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (j : G.Indices V) : IsClosed (Set.range (Z.embedAt V j)) := by
  letI : ∀ v : V, TopologicalSpace (Z.LocalPoints v.val) :=
    fun v => torusTopology (Z.localTorus v.val)
  have he : Topology.IsClosedEmbedding (Z.embedAt V j) :=
    Topology.IsClosedEmbedding.piMap fun v : V =>
      torus_closedEmbedding (Z.localTorus v.val) (j v)
  exact he.isClosed_range

/-- A compact bound for representatives in the ambient product on each component
controls the closed support on the disjoint union of the height subgroups. -/
private theorem compactSupportMod_of_bounds (g : Z.Domain V → ℂ)
    (hZ : ∀ j z, Z.embedAt V j z ∈ Z.domain V j)
    (h : ∀ j, ∃ K : Set (G.ComponentPoints V j), IsCompact K ∧
      ∀ x : Z.domain V j, g ⟨j, x⟩ ≠ 0 → ∃ z, Z.embedAt V j z * x.val ∈ K) :
    CompactSupportMod Z V g := by
  choose K hK hs using h
  let C (j : G.Indices V) := (fun x : Z.domain V j => x.val) ⁻¹' K j
  have hc (j) : IsCompact (C j) :=
    (OrbitalLift.closed_domain Z V j).isClosedEmbedding_subtypeVal.isCompact_preimage (hK j)
  have := G.finite
  have : Finite (G.Indices V) := Finite.of_surjective _ (G.onto V)
  refine ⟨_, isCompact_iUnion (fun j => (hc j).image (continuous_sigmaMk
    (σ := fun k => ↥(Z.domain V k)) (i := j))), ?_⟩
  rintro ⟨j, x⟩ hx
  have hpre : x ∈ closure (Sigma.mk j ⁻¹' Function.support g) :=
    (isOpenMap_sigmaMk (σ := fun k => ↥(Z.domain V k))
      (i := j)).preimage_closure_subset_closure_preimage hx
  have hsub : Sigma.mk j ⁻¹' Function.support g ⊆
      (fun y : Z.domain V j => y.val) ⁻¹' (Set.range (Z.embedAt V j) * K j) := by
    intro y hy
    obtain ⟨z, hz⟩ := hs j y hy
    change y.val ∈ Set.range (Z.embedAt V j) * K j
    refine Set.mem_mul.mpr ⟨Z.embedAt V j (z⁻¹), ⟨z⁻¹, rfl⟩, _, hz, ?_⟩
    rw [map_inv, inv_mul_cancel_left]
  have hcl := (closed_central_image Z V j).mul_right_of_isCompact (hK j)
  have hmem : x.val ∈ Set.range (Z.embedAt V j) * K j :=
    closure_minimal hsub (hcl.preimage continuous_subtype_val) hpre
  obtain ⟨_, ⟨t, rfl⟩, y, hy, he⟩ := Set.mem_mul.mp hmem
  have hyd : y ∈ Z.domain V j := by
    rw [← (Z.domain V j).mul_mem_cancel_left (hZ j t), he]
    exact x.property
  let u : Z.domain V j := ⟨y, hyd⟩
  exact ⟨⟨j, u⟩, Set.mem_iUnion.mpr ⟨j, u, hy, rfl⟩, t,
    congrArg (Sigma.mk j : G.ComponentPoints V j → G.Points V) he.symm⟩

/-- At infinity a projection of the joint compact set suffices at each place. -/
private theorem coordinate_bound (Lv : TransferLevels G) (ζ : Z.Character)
    (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (f : ∀ b : ↥(blocks V), (Lv.tests ζ).Local b.val) (j : G.Indices V) (v : V) :
    ∃ K : Set ((G.localGroup v.val).component (j v)).points, IsCompact K ∧
      ∀ x : Z.domain V j,
        (ofLevels Lv ζ).geometric harch Z (PiTensorProduct.tprod ℂ f) ⟨j, x⟩ ≠ 0 →
          ∃ z : Z.LocalPoints v.val,
            rationalPoints.map ((Z.localTorus v.val).embed (j v)) z * x.val v ∈ K := by
  have hn (x : Z.domain V j)
      (hx : (ofLevels Lv ζ).geometric harch Z (PiTensorProduct.tprod ℂ f) ⟨j, x⟩ ≠ 0)
      (b : ↥(blocks V)) : (ofLevels Lv ζ).block harch j x.val b (f b) ≠ 0 := by
    rw [geometric_tprod] at hx
    exact (Finset.prod_ne_zero_iff.mp hx) b (Finset.mem_univ b)
  rcases v with ⟨w | p, hv⟩
  · let A := (Lv.tests ζ).infinite
    let lab : A.Label := fun u => j ⟨Sum.inl u, harch u⟩
    obtain ⟨L, hL, hs⟩ := (f ⟨none, none_mem_blocks V⟩ lab).property.2.2.2
    have hp : Continuous (fun y : A.Points lab => y w) := continuous_apply w
    refine ⟨_, hL.image hp, ?_⟩
    intro x hx
    let a : A.Points lab := fun u => x.val ⟨Sum.inl u, harch u⟩
    obtain ⟨z, hz⟩ := hs a (hn x hx ⟨none, none_mem_blocks V⟩)
    exact ⟨z w, _, hz, rfl⟩
  · have hb := (some_mem_blocks V p).mpr hv
    obtain ⟨L, hL, hs⟩ := (f ⟨some p, hb⟩ (j ⟨Sum.inr p, hv⟩)).property.2.2
    exact ⟨L, hL, fun x hx => hs (x.val ⟨Sum.inr p, hv⟩) (hn x hx ⟨some p, hb⟩)⟩

/-- Realization of an elementary tensor of ordinary transfer tests has compact
support modulo the common central torus on the geometric height domain. -/
theorem compactSupport (F : Type) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (Lv : TransferLevels G)
    (V : Finset (Place F)) : CompactSupportStatement F G Z ζ Lv V := by
  intro harch hZ f
  refine compactSupportMod_of_bounds _ hZ (fun j => ?_)
  choose K hK hs using coordinate_bound Lv ζ harch f j
  refine ⟨_, isCompact_univ_pi hK, ?_⟩
  intro x hx
  choose z hz using fun v => hs v x hx
  exact ⟨z, fun v _ => hz v⟩

end Langlands.Stabilization.Ordinary.RealizedTests
