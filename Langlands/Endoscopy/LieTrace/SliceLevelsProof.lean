import Langlands.Endoscopy.LieTrace.SliceLevels
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Refining a period along transverse coordinates -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Module Set Filter
open scoped _root_.Topology
universe u v

namespace CosetLevel

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {V : Type v} [AddCommGroup V] [Module F V] [TopologicalSpace V] [IsModuleTopology F V]

private theorem refine_coordinates (t : F) (ht : Tendsto (fun n : ℕ => t ^ n) atTop (𝓝 0))
    {ι : Type*} [Finite ι] (c : ι → V →ₗ[F] F) (b : ι → V) (L : CosetLevel V) :
    ∃ M : CosetLevel V, ∀ x, x ∈ M.group ↔ x ∈ L.group ∧
      ∀ i (n : ℕ), (t ^ n * c i x) • b i ∈ L.group := by
  let := IsModuleTopology.isTopologicalAddGroup F V
  let A : AddSubgroup V :=
    { carrier := {x | x ∈ L.group ∧ ∀ i (n : ℕ), (t ^ n * c i x) • b i ∈ L.group}
      zero_mem' := ⟨L.group.zero_mem, fun i n => by simp⟩
      add_mem' := fun {x y} hx hy => ⟨L.group.add_mem hx.1 hy.1, fun i n => by
        rw [map_add, mul_add, add_smul]
        exact L.group.add_mem (hx.2 i n) (hy.2 i n)⟩
      neg_mem' := fun {x} hx => ⟨L.group.neg_mem hx.1, fun i n => by
        rw [map_neg, mul_neg, neg_smul]
        exact L.group.neg_mem (hx.2 i n)⟩ }
  have hopen : IsOpen (A : Set V) := by
    apply A.isOpen_of_mem_nhds (g := 0)
    have hu : ∀ᶠ x in 𝓝 (0 : V), ∀ i (n : ℕ), (t ^ n * c i x) • b i ∈ L.group := by
      refine eventually_all.mpr fun i => ?_
      let S := {p : F × V | (p.1 * c i p.2) • b i ∈ L.group}
      have ho : IsOpen S := L.isOpen.preimage
        ((continuous_fst.mul ((IsModuleTopology.continuous_of_linearMap (c i)).comp
          continuous_snd)).smul continuous_const)
      have hs : insert 0 (range fun n : ℕ => t ^ n) ×ˢ ({0} : Set V) ⊆ S := by
        rintro ⟨a, x⟩ ⟨_, hx⟩
        change x ∈ ({0} : Set V) at hx
        simp [S, mem_singleton_iff.mp hx]
      obtain ⟨_, _, _, hQ, hP, hq, hpq⟩ :=
        generalized_tube_lemma ht.isCompact_insert_range isCompact_singleton ho hs
      filter_upwards [hQ.mem_nhds (hq (mem_singleton 0))] with x hx n
      exact hpq (show (t ^ n, x) ∈ _ ×ˢ _ from
        ⟨hP (mem_insert_of_mem _ (mem_range_self n)), hx⟩)
    exact (L.isOpen.eventually_mem L.group.zero_mem).and hu
  refine ⟨⟨A, hopen, L.isCompact.of_isClosed_subset (A.isClosed_of_isOpen hopen)
    (fun _ hx => hx.1)⟩, fun _ => Iff.rfl⟩

private theorem transverse_level (t : F) (ht : Tendsto (fun n : ℕ => t ^ n) atTop (𝓝 0))
    {T W : Submodule F V} (hc : IsCompl T W) {ι : Type*} [Fintype ι]
    (b : Basis ι F W) (m : ι → ℕ) (g : V ≃ₗ[F] V)
    (hg : ∀ i, g.symm (b i : V) = t ^ m i • (b i : V)) (L : CosetLevel V) :
    ∃ M : CosetLevel V, M.group ≤ L.group ∧
      ∀ x ∈ M.group, g.symm (W.projection T hc.symm x) ∈ M.group := by
  classical
  let P := W.projectionOnto T hc.symm
  let c (i : ι) := (b.coord i).comp P
  obtain ⟨M, hM⟩ := refine_coordinates t ht c (fun i => (b i : V)) L
  refine ⟨M, fun x hx => ((hM x).mp hx).1, fun x hx => ?_⟩
  have hm := ((hM x).mp hx).2
  apply (hM _).mpr
  constructor
  · have e : g.symm (W.projection T hc.symm x) = ∑ i, (t ^ m i * c i x) • (b i : V) := by
      change g.symm (W.subtype (P x)) = _
      conv_lhs => rw [← b.sum_repr (P x), map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, map_smul, Submodule.subtype_apply, hg, smul_smul, mul_comm]
      rfl
    rw [e]
    exact L.group.sum_mem fun i _ => hm i (m i)
  · intro i n
    have e : (c i).comp (g.symm.toLinearMap.comp W.subtype) = t ^ m i • b.coord i := by
      apply b.ext
      intro j
      change b.coord i (P (g.symm (b j : V))) = _
      rw [hg, map_smul, show P (b j) = b j from W.projectionOnto_apply_left hc.symm _,
        map_smul, LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self_apply]
      by_cases h : j = i <;> simp [h]
    have he : c i (g.symm (W.projection T hc.symm x)) = t ^ m i * c i x :=
      LinearMap.congr_fun e (P x)
    rw [he, ← mul_assoc, ← pow_add]
    exact hm i (n + m i)

omit [IsTopologicalRing F] in
private theorem enlarge (g : V ≃ₗ[F] V) {M : CosetLevel V} {T : Submodule F V}
    (h : ∀ x ∈ M.group, ∃ y ∈ T, y - g.symm x ∈ M.group) :
    ∃ (E E' : CosetLevel V) (s : Finset T),
      M.group ≤ E.group ∧ M.group ≤ E'.group ∧ g '' (E.group : Set V) = E'.group ∧
      ∀ x ∈ E.group, ∃ y ∈ s, (y : V) - x ∈ M.group := by
  let := IsModuleTopology.isTopologicalAddGroup F V
  let A := M.group ⊔ M.group.map g.symm.toLinearMap.toAddMonoidHom
  have hA : M.group ≤ A := le_sup_left
  have hc : IsCompact (A : Set V) := by
    have e : (A : Set V) = (fun p : V × V => p.1 + g.symm p.2) ''
        ((M.group : Set V) ×ˢ (M.group : Set V)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨v, hv, _, ⟨w, hw, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.mp hx
        exact ⟨(v, w), ⟨hv, hw⟩, rfl⟩
      · rintro ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
        exact AddSubgroup.mem_sup.mpr ⟨v, hv, g.symm w, ⟨w, hw, rfl⟩, rfl⟩
    rw [e]
    exact (M.isCompact.prod M.isCompact).image (continuous_fst.add
      ((IsModuleTopology.continuous_of_linearMap g.symm.toLinearMap).comp continuous_snd))
  let B := A.map g.toLinearMap.toAddMonoidHom
  have hB : M.group ≤ B := by
    intro x hx
    exact ⟨g.symm x, AddSubgroup.mem_sup_right ⟨x, hx, rfl⟩, g.apply_symm_apply x⟩
  let U (y : T) := {x : V | (y : V) - x ∈ M.group}
  have hu (y : T) : IsOpen (U y) := M.isOpen.preimage (continuous_const.sub continuous_id)
  have hcover : (A : Set V) ⊆ ⋃ y, U y := by
    intro x hx
    obtain ⟨v, hv, _, ⟨w, hw, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨y, hy, hyw⟩ := h w hw
    apply mem_iUnion.mpr
    refine ⟨⟨y, hy⟩, ?_⟩
    change y - (v + g.symm w) ∈ M.group
    rw [add_comm, ← sub_sub]
    exact M.group.sub_mem hyw hv
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hu hcover
  exact ⟨⟨A, AddSubgroup.isOpen_mono hA M.isOpen, hc⟩,
    ⟨B, AddSubgroup.isOpen_mono hB M.isOpen,
      hc.image (IsModuleTopology.continuous_of_linearMap g.toLinearMap)⟩,
    s, hA, hB, rfl, fun _ hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
      exact ⟨y, hy, hxy⟩⟩

end CosetLevel

theorem sliceLevels : SliceLevelsStatement.{u,v} := by
  intro F _ _ _ V _ _ _ _ _ t ht T W hc b m g hT hg L
  obtain ⟨M, hM, hp⟩ := CosetLevel.transverse_level t ht hc b m g hg L
  have he (x : V) (hx : x ∈ M.group) : ∃ y ∈ T, y - g.symm x ∈ M.group := by
    refine ⟨_, hT _ (W.sub_projection_mem hc.symm x), ?_⟩
    rw [map_sub, sub_right_comm, sub_self, zero_sub]
    exact M.group.neg_mem (hp x hx)
  obtain ⟨E, E', s, hs⟩ := CosetLevel.enlarge g he
  exact ⟨M, E, E', s, hM, hs⟩

end Langlands.Endoscopy.LieTrace
