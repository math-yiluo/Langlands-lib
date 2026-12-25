import Langlands.Stabilization.Ordinary.Local.OpenOrbitImage
import Langlands.Stabilization.Ordinary.Local.OrbitPatchProof
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Separation.Regular

/-! # Cutting equivariant tests over an open orbit -/

open Filter Topology Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

private theorem clopen_saturation {G Z : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [Group Z] (e : Z →* G) {x : G} {U : Set G} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ W : Set G, IsClopen W ∧ x ∈ W ∧ (∀ z a, e z * a ∈ W ↔ a ∈ W) ∧
      ∀ a ∈ W, ∃ z, e z * a ∈ U := by
  obtain ⟨L, hL, hl⟩ := exists_compact_mem_nhds x
  obtain ⟨B, hb, hxb, hs⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hx) hl)
  have hb' : IsClopen B := hb
  have hc : IsCompact B := hL.of_isClosed_subset hb'.isClosed (hs.trans Set.inter_subset_right)
  let W := Set.range e * B
  have hW (a : G) : a ∈ W ↔ ∃ z, e z * a ∈ B := by
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, b, h, rfl⟩
      exact ⟨z⁻¹, by simpa using h⟩
    · rintro ⟨z, h⟩
      exact ⟨_, ⟨z⁻¹, rfl⟩, _, h, by simp⟩
  have ht (z : Z) (a : G) (ha : a ∈ W) : e z * a ∈ W := by
    obtain ⟨w, hw⟩ := (hW a).mp ha
    apply (hW _).mpr
    exact ⟨w * z⁻¹, by simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using hw⟩
  refine ⟨W, ⟨?_, hb'.isOpen.mul_left⟩, (hW x).mpr ⟨1, by simpa⟩, ?_, ?_⟩
  · unfold W
    rw [← hb'.isOpen.closure_mul]
    exact isClosed_closure.mul_right_of_isCompact hc
  · exact fun z a => ⟨fun h => by simpa using ht z⁻¹ _ h, ht z a⟩
  · intro a ha
    obtain ⟨z, hz⟩ := (hW a).mp ha
    exact ⟨z, (hs hz).1⟩

section Cut

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
  {H : LocalTestData (Sum.inr v : Place F)} {i : H.I}
  {V : Type u} [AddCommGroup V] [Module ℂ V]

private theorem cut_component {U : Set (H.C i).points} (hU : IsClopen U)
    (hZ : ∀ z a, H.embed i z * a ∈ U ↔ a ∈ U) (f : H.componentTests i) :
    ∃ b : H.componentTests i, (∀ a ∈ U, b.val a = f.val a) ∧ ∀ a ∉ U, b.val a = 0 := by
  classical
  obtain ⟨hlc, heq, L, hL, hsup⟩ := f.property
  have hm : U.indicator f.val ∈ H.componentTests i := by
    refine ⟨(LocallyConstant.indicator ⟨f.val, hlc⟩ hU).isLocallyConstant, ?_, L, hL, ?_⟩
    · intro z a
      simp only [Set.indicator, hZ, heq]
      split <;> simp
    · intro a ha
      exact hsup a (fun hz => ha (by simp [Set.indicator, hz]))
  exact ⟨⟨_, hm⟩, fun _ ha => Set.indicator_of_mem ha _, fun _ ha => Set.indicator_of_notMem ha _⟩

private theorem cover_line {X : Set (H.C i).points} {J : Type} (U : J → Set (H.C i).points)
    (hU : ∀ j, IsClopen (U j)) (hZ : ∀ j z a, H.embed i z * a ∈ U j ↔ a ∈ U j)
    (q : H.componentTests i →ₗ[ℂ] V) (w : V)
    (hzero : ∀ f : H.componentTests i, (∀ a ∈ X, f.val a = 0) → q f = 0)
    (hp : ∀ j, ∀ f : H.componentTests i, (∀ a ∈ X, a ∉ U j → f.val a = 0) → ∃ c : ℂ, q f = c • w)
    (S : Finset J) (f : H.componentTests i)
    (hf : ∀ a ∈ X, f.val a ≠ 0 → ∃ j ∈ S, a ∈ U j) : ∃ c : ℂ, q f = c • w := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hz : q f = 0 := by
      apply hzero
      intro a ha
      by_contra hn
      obtain ⟨j, hj, _⟩ := hf a ha hn
      exact Finset.notMem_empty _ hj
    exact ⟨0, by rw [hz, zero_smul]⟩
  | @insert j S _ ih =>
    obtain ⟨b, hb, hb'⟩ := cut_component (hU j) (hZ j) f
    obtain ⟨c, hc⟩ := hp j b fun a _ => hb' a
    have hd (a) (ha : a ∈ X) (hn : (f - b).val a ≠ 0) : ∃ k ∈ S, a ∈ U k := by
      change f.val a - b.val a ≠ 0 at hn
      have h : a ∉ U j := fun h => hn (sub_eq_zero.mpr (hb a h).symm)
      rw [hb' a h, sub_zero] at hn
      obtain ⟨k, hk, hk'⟩ := hf a ha hn
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (h hk').elim
      · exact ⟨k, hk, hk'⟩
    obtain ⟨d, hd'⟩ := ih (f - b) hd
    rw [map_sub] at hd'
    exact ⟨d + c, by rw [add_smul, ← hc, ← hd', sub_add_cancel]⟩

private theorem compact_cover_line {X : Set (H.C i).points} (hX : IsClosed X)
    (hz : ∀ z, ∀ a ∈ X, H.embed i z * a ∈ X)
    {J : Type} (U : J → Set (H.C i).points) (hU : ∀ j, IsClopen (U j))
    (hZ : ∀ j z a, H.embed i z * a ∈ U j ↔ a ∈ U j)
    (q : H.componentTests i →ₗ[ℂ] V) (w : V)
    (hzero : ∀ f : H.componentTests i, (∀ a ∈ X, f.val a = 0) → q f = 0)
    (hp : ∀ j, ∀ f : H.componentTests i, (∀ a ∈ X, a ∉ U j → f.val a = 0) → ∃ c : ℂ, q f = c • w)
    (f : H.componentTests i) (hf : ∀ a ∈ X, f.val a ≠ 0 → a ∈ ⋃ j, U j) :
    ∃ c : ℂ, q f = c • w := by
  obtain ⟨hlc, heq, L, hL, hsup⟩ := f.property
  have hc : IsClosed {a | f.val a ≠ 0} := (IsLocallyConstant.isOpen_fiber hlc 0).isClosed_compl
  obtain ⟨S, hS⟩ := ((hL.inter_right hX).inter_right hc).elim_finite_subcover U
    (fun j => (hU j).isOpen) (fun a ha => hf a ha.1.2 ha.2)
  apply cover_line U hU hZ q w hzero hp S f
  intro a ha hn
  obtain ⟨z, hza⟩ := hsup a hn
  have hn' : f.val (H.embed i z * a) ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (Units.ne_zero _) hn
  obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp (hS ⟨⟨hza, hz z a ha⟩, hn'⟩)
  exact ⟨j, hj, (hZ j z a).mp hj'⟩

end Cut

private theorem patch_cover {G Z : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [Group Z] (e : Z →* G) (hcentral : ∀ z y, Commute (e z) y) {x : G}
    {X D O : Set G} (hX : IsClosed X) (hz : ∀ z, ∀ a ∈ X, e z * a ∈ X)
    (hy : ∀ y : G, ∀ a ∈ X, y⁻¹ * a * y ∈ X) (hD : ∀ a ∈ D, ∀ z, e z * a ∈ D)
    (hO : ∀ a ∈ O, ∃ z y, a = e z * (y⁻¹ * x * y))
    (hDO : ∀ y : G, ∀ a ∈ D, y⁻¹ * a * y ∈ O)
    (hpatch : ∃ B, IsOpen B ∧ x ∈ B ∧ B ∩ X ⊆ D) :
    IsClosed (X \ O) ∧ ∃ U : G → Set G, (∀ y, IsClopen (U y)) ∧
      (∀ y z a, e z * a ∈ U y ↔ a ∈ U y) ∧ (O ⊆ ⋃ y, U y) ∧
      ∀ y : G, ∀ a ∈ X, y⁻¹ * a * y ∈ U y → a ∈ D := by
  obtain ⟨B, hB, hxb, hs⟩ := hpatch
  obtain ⟨W, hW, hx, hw, hmem⟩ := clopen_saturation e hB hxb
  have hsub (a) (ha : a ∈ W) (h : a ∈ X) : a ∈ D := by
    obtain ⟨z, hz'⟩ := hmem a ha
    simpa using hD _ (hs ⟨hz', hz z a h⟩) z⁻¹
  let U := fun y : G => {a | y * a * y⁻¹ ∈ W}
  have hU (y) : IsClopen (U y) :=
    hW.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hZ (y z a) : e z * a ∈ U y ↔ a ∈ U y := by
    change y * (e z * a) * y⁻¹ ∈ W ↔ y * a * y⁻¹ ∈ W
    rw [← mul_assoc, (hcentral z y).eq.symm, mul_assoc, mul_assoc, hw, mul_assoc]
  have hcov : O ⊆ ⋃ y, U y := by
    intro a ha
    obtain ⟨z, y, rfl⟩ := hO a ha
    refine Set.mem_iUnion.mpr ⟨y, (hZ _ _ _).mpr ?_⟩
    change y * (y⁻¹ * x * y) * y⁻¹ ∈ W
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hx
  have hopen : X \ O = X \ ⋃ y, U y := by
    ext a
    refine ⟨fun ha => ⟨ha.1, ?_⟩, fun ha => ⟨ha.1, fun h => ha.2 (hcov h)⟩⟩
    intro h
    obtain ⟨y, huy⟩ := Set.mem_iUnion.mp h
    have ha' : y * a * y⁻¹ ∈ X := by simpa using hy y⁻¹ a ha.1
    apply ha.2
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
      using hDO y _ (hsub _ huy ha')
  refine ⟨?_, U, hU, hZ, hcov, ?_⟩
  · rw [hopen]
    exact hX.sdiff (isOpen_iUnion fun y => (hU y).isOpen)
  · intro y a ha hu
    change y * (y⁻¹ * a * y) * y⁻¹ ∈ W at hu
    apply hsub _ _ ha
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hu

/-- The open orbit can be removed at the cost of at most one dimension. -/
theorem openOrbitImage : OpenOrbitImageStatement.{u} := by
  classical
  intro F _ _ v H i _ _ _ _ X hX hz hy x _ K hK hpatch O
  have hDO (y) (a) (ha : a ∈ orbitPatchSet (H := H) i K x) : y⁻¹ * a * y ∈ O := by
    obtain ⟨z, k, _, he⟩ := ha
    exact orbitPatchSet_conj (K := ⊤) ⟨z, k, Subgroup.mem_top _, he⟩ (Subgroup.mem_top y)
  obtain ⟨hclosed, U, hU, hZ, hO, hsub⟩ := patch_cover (O := O)
    (D := orbitPatchSet (H := H) i K x) (x := x) (H.embed i) (H.central i) hX hz hy
    (fun _ ha => orbitPatchSet_central ha) (fun _ ⟨z, y, _, h⟩ => ⟨z, y, h⟩) hDO hpatch
  refine ⟨hclosed, ?_⟩
  intro V _ _ q hq hzero
  obtain ⟨w, hp⟩ := orbitPatch.{u} F v H i K hK X (fun y _ => hy y) x V q
    (fun y _ => hq y) hzero
  refine ⟨w, fun f hf => compact_cover_line hX hz U hU hZ q w hzero ?_ f ?_⟩
  · intro y g hg
    rw [← hq y g]
    apply hp
    intro a ha hn
    exact hg _ (hy y a ha) fun hu => hn (hsub y a ha hu)
  · intro a ha hn
    exact hO (by_contra fun h => hn (hf a ⟨ha, h⟩))

end Langlands.Stabilization.Ordinary.Local
