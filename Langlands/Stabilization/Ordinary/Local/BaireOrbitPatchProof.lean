import Langlands.Stabilization.Ordinary.Local.BaireOrbitPatch
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Separation.Regular

/-! # A countable compact cover by pieces of orbits -/

open Filter Topology Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

section Groups

variable {G Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Z]

private theorem compact_open_subgroup (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    ∃ K : Subgroup G, IsCompact (K : Set G) ∧ IsOpen (K : Set G) := by
  obtain ⟨L, hL, hl⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨B, hb, hx, hs⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hl
  have hb' : IsClopen B := hb
  have hc : IsCompact B := hL.of_isClosed_subset hb'.isClosed hs
  let K : Subgroup G := {
    carrier := {g | ∀ a : G, g * a ∈ B ↔ a ∈ B}
    one_mem' := fun a => by simp
    mul_mem' := by
      intro g h hg hh a
      rw [mul_assoc, hg, hh]
    inv_mem' := by
      intro g hg a
      simpa using (hg (g⁻¹ * a)).symm }
  have hmul : ({1} : Set G) ×ˢ B ⊆ (fun p : G × G => p.1 * p.2) ⁻¹' B := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    change a = 1 at ha
    change a * b ∈ B
    rwa [ha, one_mul]
  obtain ⟨U, V, hU, _, hu, hv, hp⟩ := generalized_tube_lemma isCompact_singleton hc
    (hb'.isOpen.preimage continuous_mul) hmul
  have h (g : G) (hg : g ∈ U) (b : G) (hb : b ∈ B) : g * b ∈ B :=
    hp (show (g, b) ∈ U ×ˢ V from ⟨hg, hv hb⟩)
  have ho : IsOpen (K : Set G) := by
    apply K.isOpen_of_mem_nhds (g := 1)
    have h1 : (1 : G) ∈ U := hu (Set.mem_singleton 1)
    have h2 : (1 : G) ∈ (fun x : G => x⁻¹) ⁻¹' U := by simpa using h1
    filter_upwards [hU.mem_nhds h1, (hU.preimage continuous_inv).mem_nhds h2] with g hg hi
    intro b
    exact ⟨fun hgb => by simpa using h g⁻¹ hi _ hgb, h g hg b⟩
  refine ⟨K, hc.of_isClosed_subset (K.isClosed_of_isOpen ho) ?_, ho⟩
  intro g hg
  change ∀ a : G, g * a ∈ B ↔ a ∈ B at hg
  simpa using (hg 1).mpr hx

private theorem countable_cosets [SigmaCompactSpace G] (K : Subgroup G)
    (ho : IsOpen (K : Set G)) :
    ∃ Y : Set G, Y.Countable ∧ ∀ g : G, ∃ y ∈ Y, ∃ k ∈ K, g = y * k := by
  let U := fun y : G => {g | y⁻¹ * g ∈ K}
  have hU (y : G) : IsOpen (U y) := ho.preimage (continuous_const.mul continuous_id)
  have hcov : Set.univ ⊆ ⋃ y, U y := fun g _ =>
    Set.mem_iUnion.mpr ⟨g, show g⁻¹ * g ∈ K by simp⟩
  obtain ⟨Y, hY, hy⟩ := isLindelof_univ.elim_countable_subcover U hU hcov
  refine ⟨Y, hY, fun g => ?_⟩
  obtain ⟨y, hy', hk⟩ := Set.mem_iUnion₂.mp (hy (Set.mem_univ g))
  exact ⟨y, hy', y⁻¹ * g, hk, (mul_inv_cancel_left y g).symm⟩

private theorem relative_piece [T2Space G] [LocallyCompactSpace G]
    {X : Set G} (hX : IsClosed X) (hne : X.Nonempty) {J : Type} [Countable J]
    (D : J → Set G) (hc : ∀ j, IsCompact (D j)) (hcov : ∀ a ∈ X, ∃ j, a ∈ D j) :
    ∃ j, ∃ x ∈ X, ∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ X ⊆ D j := by
  let : LocallyCompactSpace X := hX.locallyCompactSpace
  let : Nonempty X := hne.to_subtype
  let P := fun j => (Subtype.val : X → G) ⁻¹' D j
  have hp (j) : IsClosed (P j) := (hc j).isClosed.preimage continuous_subtype_val
  have he : ⋃ j, P j = Set.univ := Set.eq_univ_of_forall fun a =>
    Set.mem_iUnion.mpr (hcov a.val a.property)
  obtain ⟨j, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hp he
  obtain ⟨U, ho, hu⟩ := isOpen_induced_iff.mp (isOpen_interior (s := P j))
  rw [← hu] at hx
  refine ⟨j, x.val, x.property, U, ho, hx, ?_⟩
  rintro a ⟨ha, h⟩
  have hm : (⟨a, h⟩ : X) ∈ interior (P j) := by rw [← hu]; exact ha
  exact (show (⟨a, h⟩ : X) ∈ P j from interior_subset hm)

private theorem compact_patch_piece [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    (e : Z →* G) (hZ : IsSigmaCompact (Set.range e)) {X R : Set G}
    (hX : IsClosed X) (hne : X.Nonempty) (hR : R.Countable)
    (hcov : ∀ a ∈ X, ∃ r ∈ R, ∃ z : Z, ∃ g : G, a = e z * (g⁻¹ * r * g))
    (K : Subgroup G) (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    ∃ t : G, ∃ x ∈ X, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ U ∩ X, ∃ z : Z, ∃ k ∈ K, a = e z * (k⁻¹ * t * k) := by
  obtain ⟨Y, hY, hy⟩ := countable_cosets K ho
  obtain ⟨E, hE, he⟩ := hZ
  let : Countable R := hR.to_subtype
  let : Countable Y := hY.to_subtype
  let J := R × Y × ℕ
  let t := fun j : J => j.2.1.val⁻¹ * j.1.val * j.2.1.val
  let f := fun (j : J) (p : G × G) => p.1 * (p.2⁻¹ * t j * p.2)
  let D := fun j : J => f j '' (E j.2.2 ×ˢ (K : Set G))
  have hD (j) : IsCompact (D j) := ((hE _).prod hc).image
    (continuous_fst.mul ((continuous_snd.inv.mul continuous_const).mul continuous_snd))
  have hd (a) (ha : a ∈ X) : ∃ j, a ∈ D j := by
    obtain ⟨r, hr, z, g, rfl⟩ := hcov a ha
    obtain ⟨y, hy', k, hk, rfl⟩ := hy g
    have hz : e z ∈ ⋃ n, E n := by rw [he]; exact Set.mem_range_self _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    refine ⟨(⟨r, hr⟩, ⟨y, hy'⟩, n), (e z, k), ⟨hn, hk⟩, ?_⟩
    simp only [f, t, mul_inv_rev, mul_assoc]
  obtain ⟨j, x, hx, U, hU, hxu, hs⟩ := relative_piece hX hne D hD hd
  refine ⟨t j, x, hx, U, hU, hxu, ?_⟩
  intro a ha
  obtain ⟨⟨c, k⟩, ⟨hc', hk⟩, rfl⟩ := hs ha
  have hz : c ∈ Set.range e := by rw [← he]; exact Set.mem_iUnion.mpr ⟨j.2.2, hc'⟩
  obtain ⟨z, rfl⟩ := hz
  exact ⟨z, k, hk, rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem rebase_patch (e : Z →* G) (hcentral : ∀ z y, Commute (e z) y)
    (K : Subgroup G) {t x a : G}
    (hx : ∃ w : Z, ∃ k ∈ K, x = e w * (k⁻¹ * t * k))
    (ha : ∃ z : Z, ∃ l ∈ K, a = e z * (l⁻¹ * t * l)) :
    ∃ z : Z, ∃ l ∈ K, a = e z * (l⁻¹ * x * l) := by
  obtain ⟨w, k, hk, rfl⟩ := hx
  obtain ⟨z, l, hl, rfl⟩ := ha
  refine ⟨z * w⁻¹, k⁻¹ * l, K.mul_mem (K.inv_mem hk) hl, ?_⟩
  have h (g : G) : g⁻¹ * (e w * (k⁻¹ * t * k)) * g = e w * ((k * g)⁻¹ * t * (k * g)) := by
    rw [← mul_assoc, (hcentral w g⁻¹).eq.symm, mul_inv_rev]
    simp only [mul_assoc]
  rw [h, mul_inv_cancel_left, map_mul, map_inv, mul_assoc (e z) (e w)⁻¹, inv_mul_cancel_left]

end Groups

/-- The Baire category argument for one finite-place component. -/
theorem baireOrbitPatch : BaireOrbitPatchStatement := by
  intro F _ _ v H i _ _ _ _ _ hZ X hX hne R hR hcov
  obtain ⟨K, hc, ho⟩ := compact_open_subgroup (H.C i).points
  obtain ⟨t, x, hx, U, hU, hu, hs⟩ := compact_patch_piece (H.embed i) hZ hX hne hR
    (fun a ha => by
      obtain ⟨r, hr, z, g, _, he⟩ := hcov a ha
      exact ⟨r, hr, z, g, he⟩) K hc ho
  exact ⟨x, hx, K, hc, ho, U, hU, hu, fun _ ha =>
    rebase_patch (H.embed i) (H.central i) K (hs x ⟨hu, hx⟩) (hs _ ha)⟩

end Langlands.Stabilization.Ordinary.Local
