import Langlands.Representation.Homological.StableLattice

/-! # Compact open stabilizers for actions on lattices -/

open Filter Topology MulAction CategoryTheory
open scoped Pointwise

universe u v

namespace Langlands.SmoothRep.Flag.StableLattice

variable {E T : Type u} [AddCommGroup E] [TopologicalSpace E]
  [Group T] [DistribMulAction T E] {t : T}
  {G : Type u} [Group G] [TopologicalSpace G] [DistribMulAction G E]
  [ContinuousSMul G E] [SMulCommClass G T E]

omit [TopologicalSpace E] [TopologicalSpace G] [ContinuousSMul G E] in
theorem smul_comm_subgroup (g : G) (s : T) (L : AddSubgroup E) :
    g • s • L = s • g • L := by
  apply SetLike.coe_injective
  simp only [AddSubgroup.coe_pointwise_smul, smul_comm g s]

instance : MulAction G (StableLattice E t) where
  smul g x := ⟨g • x.val, x.property.1.smul g, x.property.2.1.smul g, by
    rw [← smul_comm_subgroup]
    exact AddSubgroup.pointwise_smul_le_pointwise_smul_iff.mpr x.property.2.2⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

theorem smul_val (g : G) (x : StableLattice E t) : (g • x).val = g • x.val := rfl

variable [IsTopologicalGroup G]

theorem opened (x : StableLattice E t) : IsOpen (stabilizer G x : Set G) := by
  have h : ∀ᶠ g : G in 𝓝 1, ∀ a ∈ x.val, g • a ∈ x.val := by
    apply x.property.2.1.eventually_forall_of_forall_eventually
    intro a ha
    exact (continuous_smul.tendsto ((1 : G), a)).eventually
      (x.property.1.eventually_mem (show (1 : G) • a ∈ x.val by simpa))
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : G))
  have hinv : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1 : G))
  filter_upwards [h, hinv.eventually h] with g hg hgi
  apply mem_stabilizer_iff.mpr
  apply Subtype.ext
  rw [smul_val]
  apply le_antisymm
  · rintro a ⟨b, hb, rfl⟩
    exact hg b hb
  · intro a ha
    exact AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (hgi a ha)

variable [ContinuousConstSMul T E]

theorem compact (ht : Contracts E t) (a : E)
    (ha : IsClosedEmbedding fun g : G => (g • a, g⁻¹ • a)) (x : StableLattice E t) :
    IsCompact (stabilizer G x : Set G) := by
  obtain ⟨n, hn⟩ := (ht {a} isCompact_singleton _ (x.property.1.mem_nhds x.val.zero_mem)).exists
  have haux : ∀ g ∈ stabilizer G x, g • a ∈ (t ^ n)⁻¹ • x.val := by
    intro g hg
    apply AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr
    rw [inv_inv, ← smul_comm g]
    have he : g • x.val = x.val := congrArg (fun y : StableLattice E t => y.val)
      (mem_stabilizer_iff.mp hg)
    exact he ▸ AddSubgroup.smul_mem_pointwise_smul _ g x.val (hn a rfl)
  have hK := x.property.2.1.smul (t ^ n)⁻¹
  exact (ha.isCompact_preimage (hK.prod hK)).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (opened x))
    (fun g hg => ⟨haux g hg, haux g⁻¹ ((stabilizer G x).inv_mem hg)⟩)

theorem action (ht : Contracts E t) (a : E)
    (ha : IsClosedEmbedding fun g : G => (g • a, g⁻¹ • a)) :
    Action G (Near (scale (t := t) (E := E))) where
  stable g x y h := by
    constructor
    · exact AddSubgroup.pointwise_smul_le_pointwise_smul_iff.mpr h.1
    · change t • g • y.val ≤ g • x.val
      rw [← smul_comm_subgroup]
      exact AddSubgroup.pointwise_smul_le_pointwise_smul_iff.mpr h.2
  opened := opened
  compact := compact ht a ha

/-- A linear action detected by one vector and its inverse orbit gives a uniform bound. -/
theorem bound [IsTopologicalAddGroup E] [T2Space G] [TotallyDisconnectedSpace G]
    (ht : Contracts E t) (a : E) (ha : IsClosedEmbedding fun g : G => (g • a, g⁻¹ • a))
    (z : StableLattice E t) :
    ∃ d : ℕ, ∀ X : SmoothRep.{0,u,max u v} ℂ G, HasProjectiveDimensionLE X d := by
  have : Nonempty (StableLattice E t) := ⟨z⟩
  exact ⟨stepIndex z, fun X => dimension.{u,v} X (shrink ht) (action ht a ha) _ (length_le z)⟩

end Langlands.SmoothRep.Flag.StableLattice
