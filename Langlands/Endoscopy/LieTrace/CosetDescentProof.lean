import Langlands.Endoscopy.LieTrace.CosetDescent

/-! # Proof of the local descent criterion for Howe finiteness -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis Set Filter
open scoped _root_.Topology
universe u v

namespace CosetDescent

variable {V : Type u} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {I : Type v} (D : I → Module.Dual ℂ (SchwartzBruhat V)) (d : ℕ → V ≃ₜ+ V)

private lemma finite_quotient (L : CosetLevel V) {C : Set V} (hC : IsCompact C) :
    (QuotientAddGroup.mk' L.group '' C).Finite := by
  let π := QuotientAddGroup.mk' L.group
  let : TopologicalSpace (V ⧸ L.group) := ⊥
  let : DiscreteTopology (V ⧸ L.group) := ⟨rfl⟩
  have hπ : IsLocallyConstant π := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have hc : Continuous (fun y => y - x) := continuous_id.sub continuous_const
    have hx : (fun y => y - x) ⁻¹' (L.group : Set V) ∈ 𝓝 x :=
      hc.continuousAt (L.isOpen.mem_nhds (by simp))
    filter_upwards [hx] with y hy
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).2 hy
  exact (hC.image hπ.continuous).finite_of_discrete

lemma finite_values (L : CosetLevel V) {C : Set V} (hC : IsCompact C) :
    (cosetValues D L '' C).Finite := by
  classical
  let π := QuotientAddGroup.mk' L.group
  let Q := π '' C
  have hQ : Q.Finite := finite_quotient L hC
  let : Fintype Q := hQ.fintype
  have hr (b : Q) : ∃ t : V, t ∈ C ∧ π t = b.val := b.property
  choose t _ ht using hr
  refine (finite_range (fun b : Q => cosetValues D L (t b))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  let b : Q := ⟨π x, x, hx, rfl⟩
  refine ⟨b, ?_⟩
  have he : π (t b) = π x := ht b
  unfold cosetValues
  refine congrArg (LinearMap.pi D) ?_
  apply Hecke.TestFunction.ext
  intro y
  simp only [latticeCosetTest_apply, show QuotientAddGroup.mk' L.group = π from rfl, he]

/-- The coset of the coarser level is a finite disjoint union of cosets at the finer
level. The shifts can be taken independently of the center. -/
theorem sum_refinement (L M : CosetLevel V) (hML : M.group ≤ L.group) :
    ∃ (Q : Type u) (_ : Fintype Q) (_ : Nonempty Q) (t : Q → V),
      (∀ b, t b ∈ L.group) ∧ ∀ x, cosetValues D L x = ∑ b : Q, cosetValues D M (x + t b) := by
  classical
  let π := QuotientAddGroup.mk' M.group
  let Q := π '' (L.group : Set V)
  have hQ : Q.Finite := finite_quotient M L.isCompact
  let : Fintype Q := hQ.fintype
  have hr (b : Q) : ∃ t : V, t ∈ L.group ∧ π t = b.val := b.property
  choose t ht hπ using hr
  refine ⟨Q, inferInstance, ⟨⟨π 0, 0, L.group.zero_mem, rfl⟩⟩, t, ht, fun x => ?_⟩
  have he : latticeCosetTest L.group L.isOpen L.isCompact x =
      ∑ b : Q, latticeCosetTest M.group M.isOpen M.isCompact (x + t b) := by
    apply Hecke.TestFunction.ext
    intro y
    simp only [Submodule.coe_sum, Finset.sum_apply, latticeCosetTest_apply,
      show QuotientAddGroup.mk' M.group = π from rfl, map_add, hπ]
    have hmem : QuotientAddGroup.mk' L.group y = QuotientAddGroup.mk' L.group x ↔
        y - x ∈ L.group := by
      rw [← sub_eq_zero, ← map_sub]
      exact QuotientAddGroup.eq_zero_iff _
    have hiff (b : Q) : π y = π x + b.val ↔ π (y - x) = b.val := by
      rw [map_sub, sub_eq_iff_eq_add']
    by_cases hy : y - x ∈ L.group
    · let b₀ : Q := ⟨π (y - x), y - x, hy, rfl⟩
      rw [ite_eq_left (hmem.mpr hy), Finset.sum_eq_single b₀]
      · rw [ite_eq_left ((hiff b₀).mpr rfl)]
      · intro b _ hb
        exact ite_eq_right (fun h => hb (Subtype.ext ((hiff b).mp h).symm))
      · simp
    · rw [ite_eq_right (hmem.not.mpr hy), Finset.sum_eq_zero]
      intro b _
      apply ite_eq_right
      intro h
      have hz : π ((y - x) - t b) = 0 := by rw [map_sub, hπ, (hiff b).mp h, sub_self]
      have hm : (y - x) - t b ∈ M.group := (QuotientAddGroup.eq_zero_iff _).mp hz
      apply hy
      simpa using L.group.add_mem (hML hm) (ht b)
  unfold cosetValues
  rw [he, map_sum]

/-- Uniform bound on the span for arbitrary scales of centers in `C`. -/
def Good (L : CosetLevel V) (C : Set V) : Prop :=
  ∃ W : Submodule ℂ (I → ℂ), W.FG ∧
    ∀ (n : ℕ) (x : V), d n x ∈ C → cosetValues D L x ∈ W

lemma good_compact (L : CosetLevel V) {C : Set V} (hC : IsCompact C)
    (h : ∀ z ∈ C, ∃ U ∈ 𝓝 z, Good D d L U) : Good D d L C := by
  apply hC.induction_on (p := Good D d L)
  · exact ⟨⊥, Submodule.fg_bot, fun _ _ hx => hx.elim⟩
  · rintro A B hAB ⟨W, hW, hw⟩
    exact ⟨W, hW, fun n x hx => hw n x (hAB hx)⟩
  · rintro A B ⟨W, hW, hw⟩ ⟨T, hT, ht⟩
    refine ⟨W ⊔ T, hW.sup hT, fun n x hx => ?_⟩
    rcases hx with hx | hx
    · exact (le_sup_left : W ≤ W ⊔ T) (hw n x hx)
    · exact (le_sup_right : T ≤ W ⊔ T) (ht n x hx)
  · intro x hx
    obtain ⟨U, hu, hg⟩ := h x hx
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hu, hg⟩

lemma bounded_scales (L : CosetLevel V) {U : Set V} (hU : IsCompact U) (N : ℕ) :
    ∃ W : Submodule ℂ (I → ℂ), W.FG ∧
      ∀ n ≤ N, ∀ x, d n x ∈ U → cosetValues D L x ∈ W := by
  let s (n : ℕ) := cosetValues D L '' (d n ⁻¹' U)
  have hs (n : ℕ) : (s n).Finite := finite_values D L
    ((d n).toHomeomorph.isCompact_preimage.mpr hU)
  refine ⟨_, Submodule.fg_span ((finite_Iic N).biUnion (t := s) fun n _ => hs n), ?_⟩
  intro n hn x hx
  exact Submodule.subset_span (mem_biUnion hn ⟨x, hx, rfl⟩)

private lemma good_of_recurrence (M : CosetLevel V) {U K : Set V} (hU : IsCompact U)
    (hK : Good D d M K)
    (hstep : ∀ᶠ n in atTop, ∀ x, d (n + 1) x ∈ U →
        cosetValues D M x ∈ Submodule.span ℂ (cosetValues D M '' (d n ⁻¹' (U ∪ K)))) :
    Good D d M U := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstep
  obtain ⟨W, hW, hw⟩ := hK
  obtain ⟨T, hT, ht⟩ := bounded_scales D d M hU N
  refine ⟨W ⊔ T, hW.sup hT, ?_⟩
  intro n
  induction n with
  | zero =>
    exact fun x hx => (le_sup_right : T ≤ W ⊔ T) (ht 0 (Nat.zero_le _) x hx)
  | succ n ih =>
    intro x hx
    by_cases hn : N ≤ n
    · refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ
          (cosetValues D M '' (d n ⁻¹' (U ∪ K))) ≤ W ⊔ T) (hN n hn x hx)
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with hu | hk
      · exact ih y hu
      · exact (le_sup_left : W ≤ W ⊔ T) (hw n y hk)
    · exact (le_sup_right : T ≤ W ⊔ T) (ht (n + 1) (Nat.lt_of_not_ge hn) x hx)

lemma good_coarser (hd : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0))
    (L M : CosetLevel V) (hML : M.group ≤ L.group)
    {z : V} {U : Set V} (hu : U ∈ 𝓝 z) (hU : IsCompact U) (hg : Good D d M U) :
    ∃ P ∈ 𝓝 z, Good D d L P := by
  obtain ⟨W, hW, hw⟩ := hg
  obtain ⟨Q, hQ, _, t, _, hshift⟩ := sum_refinement D L M hML
  have hadd : (fun p : V × V => p.1 + p.2) ⁻¹' U ∈ 𝓝 (z, (0 : V)) :=
    continuous_add.continuousAt (by simpa using hu)
  obtain ⟨P, hP, S, hS, hPS⟩ := mem_nhds_prod_iff.mp hadd
  have he : ∀ᶠ n in atTop, ∀ b : Q, d n (t b) ∈ S :=
    eventually_all.mpr fun b => hd (t b) hS
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨T, hT, ht⟩ := bounded_scales D d L hU N
  refine ⟨P ∩ U, inter_mem hP hu, W ⊔ T, hW.sup hT, fun n x hx => ?_⟩
  rcases le_total n N with hn | hn
  · exact (le_sup_right : T ≤ W ⊔ T) (ht n hn x hx.2)
  · apply (le_sup_left : W ≤ W ⊔ T)
    rw [hshift]
    apply W.sum_mem
    intro b _
    apply hw n
    rw [map_add]
    exact hPS (show (d n x, d n (t b)) ∈ P ×ˢ S from ⟨hx.1, hN n hn b⟩)

private lemma good_local (hd : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0))
    {r : V → ℕ} (h : CosetDescent D d r) (z : V) (hz : z ≠ 0) (L : CosetLevel V) :
    ∃ P ∈ 𝓝 z, Good D d L P := by
  induction z using WellFounded.induction (measure r).wf generalizing L with
  | h z ih =>
    obtain ⟨M, U, K, hML, hu, hU, hK, hr, hstep⟩ := h z hz L
    apply good_coarser D d hd L M hML hu hU
    apply good_of_recurrence D d M hU _ hstep
    exact good_compact D d M hK fun w hw => ih w (hr w hw).2 (hr w hw).1 M

/-- At the first entry into a fixed compact open subgroup, a center starting
outside must be in the compact difference with its image under `d 1`. -/
private lemma all_centers (h0 : ∀ x, d 0 x = x) (hs : ∀ n x, d (n + 1) x = d 1 (d n x))
    (hd : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0)) {r : V → ℕ} (h : CosetDescent D d r)
    (L : CosetLevel V) :
    ∃ W : Submodule ℂ (I → ℂ), W.FG ∧ ∀ x, cosetValues D L x ∈ W := by
  classical
  let B := (L.group : Set V)
  let C := B \ (d 1 '' B)
  have hC : IsCompact C := L.isCompact.diff ((d 1).toHomeomorph.isOpenMap B L.isOpen)
  have hz : (0 : V) ∉ C := fun hc => hc.2 ⟨0, L.group.zero_mem, map_zero _⟩
  obtain ⟨W, hW, hw⟩ := good_compact D d L hC fun z hzc =>
    good_local D d hd h z (fun he => hz (he ▸ hzc)) L
  let T := Submodule.span ℂ (cosetValues D L '' B)
  have hT : T.FG := Submodule.fg_span (finite_values D L L.isCompact)
  refine ⟨W ⊔ T, hW.sup hT, fun x => ?_⟩
  have hex : ∃ n, d n x ∈ B :=
    ((hd x).eventually (L.isOpen.eventually_mem L.group.zero_mem)).exists
  have hm := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he, h0] at hm
    exact (le_sup_right : T ≤ W ⊔ T) (Submodule.subset_span ⟨x, hm, rfl⟩)
  | succ n =>
    rw [he] at hm
    refine (le_sup_left : W ≤ W ⊔ T) (hw (n + 1) x ⟨hm, ?_⟩)
    rintro ⟨y, hy, heq⟩
    rw [hs n x] at heq
    have hmin : n < Nat.find hex := by rw [he]; exact Nat.lt_succ_self _
    exact Nat.find_min hex hmin ((d 1).injective heq ▸ hy)

lemma howe (B : CosetLevel V)
    (h : ∀ L : CosetLevel V, ∃ W : Submodule ℂ (I → ℂ), W.FG ∧
      ∀ x, cosetValues D L x ∈ W) : HoweFinite D := by
  intro A hA
  let L : CosetLevel V := ⟨B.group ⊓ A, B.isOpen.inter hA,
    B.isCompact.inter_right (A.isClosed_of_isOpen hA)⟩
  obtain ⟨W, hW, hw⟩ := h L
  have : FiniteDimensional ℂ W := W.fg_iff_finiteDimensional.mp hW
  have hL : latticeInvariantTests L.group ≤ W.comap (LinearMap.pi D) := by
    rw [← (show Submodule.span ℂ (range (latticeCosetTest L.group L.isOpen L.isCompact)) =
      latticeInvariantTests L.group from latticeCosetSpan L.group L.isOpen L.isCompact)]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact hw x
  let φ : latticeInvariantTests A →ₗ[ℂ] W :=
    ((LinearMap.pi D).comp (latticeInvariantTests A).subtype).codRestrict W
      fun f => hL (show f.val ∈ latticeInvariantTests L.group from fun t ht => f.property t ht.2)
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range φ.dualMap)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨(LinearMap.proj i).comp W.subtype, rfl⟩

end CosetDescent

theorem cosetDescent : CosetDescentStatement.{u,v} := by
  intro V _ _ _ I D d r hB h0 hs hd h
  obtain ⟨B⟩ := hB
  exact CosetDescent.howe D B (CosetDescent.all_centers D d h0 hs hd h)

end Langlands.Endoscopy.LieTrace
