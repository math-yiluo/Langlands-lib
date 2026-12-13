import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Testing centrality using a finite invariant measure -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Filter Set
open scoped Topology commutatorElement

variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)

/-- A compact set on which commutation, together with commutation with the
rational subgroup, detects central elements. -/
def kpTraceCentralTest (K : Set G) : Prop :=
  IsCompact K ∧ ∀ z : G, (∀ a ∈ Γ, Commute a z) → (∀ k ∈ K, Commute k z) →
    z ∈ Subgroup.center G

theorem exists_kpTraceCentralTest [SigmaCompactSpace G] {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (q : G → X) (hq : Continuous q)
    (hs : Function.Surjective q) (he : ∀ a b, q a = q b → ∃ γ ∈ Γ, a = γ * b)
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (hr : ∀ g : G, ∃ t : X → X, MeasurePreserving t μ μ ∧ ∀ a, t (q a) = q (a * g)) :
    ∃ K : Set G, kpTraceCentralTest Γ K := by
  let S : ℕ → Set X := fun n => q '' compactCovering G n
  have hm : Monotone S := fun _ _ h => image_mono (compactCovering_subset G h)
  have hu : ⋃ n, S n = univ := by
    simp only [S, ← image_iUnion, iUnion_compactCovering, image_univ, hs.range_eq]
  have ht : Tendsto (μ ∘ S) atTop (𝓝 (μ univ)) := by
    rw [← hu]
    exact tendsto_measure_iUnion_atTop hm
  have hlt : μ univ < μ univ + μ univ :=
    ENNReal.lt_add_right (measure_lt_top _ _).ne (Measure.measure_univ_ne_zero.mpr hμ)
  obtain ⟨n, hn⟩ := ((ht.add ht).eventually (lt_mem_nhds hlt)).exists
  change μ univ < μ (S n) + μ (S n) at hn
  refine ⟨compactCovering G n, isCompact_compactCovering G n, ?_⟩
  intro z hz hk
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨t, hmt, htg⟩ := hr g
  have hsn : MeasurableSet (S n) := ((isCompact_compactCovering G n).image hq).measurableSet
  have ha : μ univ < μ (S n) + μ (t ⁻¹' S n) := by
    rw [hmt.measure_preimage hsn.nullMeasurableSet]
    exact hn
  obtain ⟨_, ⟨a, ha, rfl⟩, hb⟩ := nonempty_inter_of_measure_lt_add μ (hmt.measurable hsn)
    (subset_univ _) (subset_univ _) ha
  rw [mem_preimage, htg] at hb
  obtain ⟨b, hb, heq⟩ := hb
  obtain ⟨γ, hγ, eq⟩ := he _ _ heq.symm
  have hg : g = a⁻¹ * (γ * b) := by rw [← eq, inv_mul_cancel_left]
  rw [hg]
  exact ((hk a ha).inv_left.mul_left ((hz γ hγ).mul_left (hk b hb))).eq

variable [IsTopologicalGroup G]

private theorem small_commutators {K U : Set G} (hK : IsCompact K) (hU : IsOpen U) (hu : 1 ∈ U)
    (x : G) : ∃ W ∈ 𝓝 x, ∀ a ∈ W, ∀ b ∈ W, ∀ k ∈ K, ⁅k, a⁻¹ * b⁆ ∈ U := by
  let f : (G × G) × G → G := fun z => ⁅z.2, z.1.1⁻¹ * z.1.2⁆
  have hf : Continuous f := by unfold f; simp only [commutatorElement_def]; fun_prop
  have h : {(x, x)} ×ˢ K ⊆ f ⁻¹' U := by
    rintro ⟨p, k⟩ ⟨hp, _⟩
    change p = (x, x) at hp
    subst p
    simpa [f, commutatorElement_def] using hu
  obtain ⟨V, T, ho, _, hv, ht, he⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage hf) h
  obtain ⟨Y, hy, Z, hz, hYZ⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds (singleton_subset_iff.mp hv))
  exact ⟨Y ∩ Z, inter_mem hy hz, fun a ha b hb k hk =>
    he (a := ((a, b), k)) ⟨hYZ ⟨ha.1, hb.2⟩, ht hk⟩⟩

omit [IsTopologicalGroup G] [TopologicalSpace G] in
private theorem commutator_cancel_center {z w : G} (hz : z ∈ Subgroup.center G)
    (hw : w ∈ Subgroup.center G) (a b k : G) :
    ⁅k, (a * z)⁻¹ * (b * w)⁆ = ⁅k, a⁻¹ * b⁆ := by
  have he : (a * z)⁻¹ * (b * w) = a⁻¹ * b * (z⁻¹ * w) := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc a⁻¹ b, ← mul_assoc,
      ← Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hz) (a⁻¹ * b), mul_assoc]
  rw [he, commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp ((Subgroup.center G).mul_mem ((Subgroup.center G).inv_mem hz) hw) k),
    mul_one, mul_inv_cancel_right]

/-- The part of the center reduced into `B` by translations from `D`. -/
def kpTraceReducedCenter (D : Subgroup G) (B : Set G) : Set G :=
  {z | z ∈ Subgroup.center G ∧ ∃ a ∈ D, a * z ∈ B}

/-- Upgrade reduction by a subgroup centralizing the lattice to reduction by the
central elements of the lattice, when the commutators are isolated at one. -/
theorem kpTrace_compact_central_reduction {K : Set G} (hK : kpTraceCentralTest Γ K)
    (D : Subgroup G) (hd : D ≤ Γ) (hc : ∀ a ∈ D, ∀ γ ∈ Γ, Commute γ a)
    {U : Set G} (ho : IsOpen U) (hu : 1 ∈ U) (hi : ∀ a ∈ D, ∀ k ∈ K, ⁅k, a⁆ ∈ U → ⁅k, a⁆ = 1)
    {B : Set G} (hB : IsCompact B) :
    ∃ L : Set G, IsCompact L ∧ kpTraceReducedCenter D B ⊆ kpTraceReducedCenter (Γ ⊓ Subgroup.center G) L := by
  refine hB.induction_on (p := fun S => ∃ L : Set G, IsCompact L ∧
    kpTraceReducedCenter D S ⊆ kpTraceReducedCenter (Γ ⊓ Subgroup.center G) L) ?_ ?_ ?_ ?_
  · exact ⟨∅, isCompact_empty, fun _ ⟨_, _, _, h⟩ => h.elim⟩
  · rintro S T h ⟨L, hl, hlt⟩
    exact ⟨L, hl, fun _ ⟨hz, a, ha, he⟩ => hlt ⟨hz, a, ha, h he⟩⟩
  · rintro S T ⟨L, hl, hls⟩ ⟨M, hm, hmt⟩
    refine ⟨L ∪ M, hl.union hm, ?_⟩
    rintro z ⟨hz, a, ha, h | h⟩
    · obtain ⟨_, b, hb, he⟩ := hls (a := z) ⟨hz, a, ha, h⟩
      exact ⟨hz, b, hb, Or.inl he⟩
    · obtain ⟨_, b, hb, he⟩ := hmt (a := z) ⟨hz, a, ha, h⟩
      exact ⟨hz, b, hb, Or.inr he⟩
  · intro x _
    obtain ⟨W, hw, hW⟩ := small_commutators hK.1 ho hu x
    refine ⟨W ∩ B, by rw [inter_comm]; exact inter_mem_nhdsWithin _ hw, ?_⟩
    by_cases h : (kpTraceReducedCenter D (W ∩ B)).Nonempty
    · obtain ⟨z, hz, a, ha, haz, _⟩ := h
      refine ⟨(fun t => a⁻¹ * t) '' B, hB.image (continuous_const.mul continuous_id), ?_⟩
      rintro w ⟨hw', b, hb, hbw, hB'⟩
      have hd' := D.mul_mem (D.inv_mem ha) hb
      have hm : a⁻¹ * b ∈ Subgroup.center G := by
        apply hK.2 _ (hc _ hd')
        intro k hk
        apply commutatorElement_eq_one_iff_mul_comm.mp
        apply hi _ hd' k hk
        rw [← commutator_cancel_center hz hw']
        exact hW _ haz _ hbw _ hk
      exact ⟨hw', _, ⟨hd hd', hm⟩, b * w, hB', (mul_assoc _ _ _).symm⟩
    · exact ⟨∅, isCompact_empty, fun z hz => (h ⟨z, hz⟩).elim⟩

/-- Transfer compact representatives of the linear center across a proper finite
cover that is injective on the rational subgroup. -/
theorem kpTrace_compact_center_of_projection [T2Space G]
    {H : Type*} [Group H] [TopologicalSpace H] (p : G →* H) (hp : IsProperMap p)
    (hs : Function.Surjective p) (hf : (p.ker : Set G).Finite) (hj : Set.InjOn p Γ)
    {K : Set G} (hK : kpTraceCentralTest Γ K) {B : Set H} (hB : IsCompact B)
    (hr : ∀ z ∈ Subgroup.center H, ∃ a ∈ Γ, p a ∈ Subgroup.center H ∧ p a * z ∈ B) :
    ∃ L : Set G, IsCompact L ∧ ∀ z ∈ Subgroup.center G,
      ∃ a ∈ Γ, a ∈ Subgroup.center G ∧ a * z ∈ L := by
  let D := Γ ⊓ (Subgroup.center H).comap p
  have hc : ∀ a ∈ D, ∀ γ ∈ Γ, Commute γ a := by
    intro a ha γ hγ
    apply hj (Γ.mul_mem hγ ha.1) (Γ.mul_mem ha.1 hγ)
    rw [map_mul, map_mul, Subgroup.mem_center_iff.mp (show p a ∈ Subgroup.center H from ha.2) (p γ)]
  let U := ((p.ker : Set G) \ {1})ᶜ
  have ho : IsOpen U := (hf.sdiff (t := {1})).isClosed.isOpen_compl
  have hu : 1 ∈ U := fun h => h.2 rfl
  have hi : ∀ a ∈ D, ∀ k ∈ K, ⁅k, a⁆ ∈ U → ⁅k, a⁆ = 1 := by
    intro a ha k _ h
    have he : ⁅k, a⁆ ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact Subgroup.mem_center_iff.mp ha.2 _
    exact by_contra fun hn => h ⟨he, hn⟩
  obtain ⟨L, hl, hlt⟩ := kpTrace_compact_central_reduction Γ hK D inf_le_left hc ho hu hi
    (hp.isCompact_preimage hB)
  refine ⟨L, hl, ?_⟩
  intro z hz
  have hz' : p z ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨w, rfl⟩ := hs y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz]
  obtain ⟨a, ha, ha', he⟩ := hr _ hz'
  have he' : a * z ∈ p ⁻¹' B := by rw [mem_preimage, map_mul]; exact he
  obtain ⟨_, b, hb, he⟩ := hlt (a := z) ⟨hz, a, ⟨ha, ha'⟩, he'⟩
  exact ⟨b, hb.1, hb.2, he⟩

end Langlands.KazhdanPatterson
