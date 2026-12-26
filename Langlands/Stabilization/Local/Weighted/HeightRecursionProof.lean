import Langlands.Stabilization.Local.Weighted.HeightRecursionStatement
import Langlands.Stabilization.Local.Weighted.EquivariantProof
import Langlands.Endoscopy.SimultaneousTransferQuotient
import Langlands.Stabilization.Local.WeightedCharacters.PadicThetaProof

/-! # Descent and localization along a finite Levi interval -/

noncomputable section
open Classical Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

private theorem q_ext (A : Tests) {x y : A.Q} (h : ∀ i, A.eval i x = A.eval i y) : x = y := by
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
  obtain ⟨g, rfl⟩ := A.kernel.mkQ_surjective y
  exact (A.classOf_eq_iff f g).mpr h

private theorem component_multiplier (M G : LeviChart) (p : M.A → G.A)
    (T : SchwartzBruhat G.G →ₗ[ℂ] M.orb.almost.Q) (ht : M.AlmostHeight G p T)
    (z : M.A) (f : SchwartzBruhat G.G) (b : G.A → ℂ) :
    M.orb.component z (T (G.height.compactCut b f)) = b (p z) • M.orb.component z (T f) := by
  apply q_ext M.orb.compact
  intro i
  rw [map_smul, WeightedCharacters.slice_eval, WeightedCharacters.slice_eval, ht]
  by_cases he : M.orb.ht i = z <;> simp [HeightChart.point, he]

variable {ι : Type*} [PartialOrder ι] [Fintype ι] {C : ι → LeviChart}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {J : ∀ i, V →ₗ[ℂ] Distribution (C i).G}
  {φ : ∀ l i, SchwartzBruhat (C i).G →ₗ[ℂ] (C l).orb.almost.Q}
  {Y : ι → Type*} {δ : ∀ i, Y i → Module.End ℂ (SchwartzBruhat (C i).G)}
  {q : ∀ i, Y i → ∀ k, SchwartzBruhat (C i).G →ₗ[ℂ] SchwartzBruhat (C k).G}
  {S : Set V} {h : ∀ i, V → (C i).A} {p : ∀ l i, (C l).A → (C i).A}
  {I : ∀ i, V →ₗ[ℂ] Dist (C i).orb.almost}

private abbrev diff (J : ∀ i, V →ₗ[ℂ] Distribution (C i).G)
    (φ : ∀ l i, SchwartzBruhat (C i).G →ₗ[ℂ] (C l).orb.almost.Q)
    (I : ∀ i, V →ₗ[ℂ] Dist (C i).orb.almost) (i : ι) :=
  weightedDifference (L := fun l => (C l).orb.almost) (J i) (fun l => φ l i) I

omit [PartialOrder ι] in
private theorem diff_val (i : ι) (γ : V) (f : SchwartzBruhat (C i).G) :
    diff (C := C) J φ I i γ f = J i γ f - ∑ l, I l γ (φ l i f) := by
  simp only [diff, weightedDifference, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.dualMap_apply]

private theorem descent (hc : WeightedConjugation C J φ δ q) (i : ι)
    (hi : ∀ k, k < i → WeightedRow C J φ I k) (γ : V) :
    (C i).orb.compact.kernel ≤ LinearMap.ker (diff (C := C) J φ I i γ) := by
  refine (hc.2.1 i).trans (iSup_le fun y => ?_)
  rintro _ ⟨f, rfl⟩
  obtain ⟨hq, hJ, hφ⟩ := hc.2.2 i y
  rw [LinearMap.mem_ker, diff_val, hJ]
  simp only [hφ, map_add, map_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun l k => I l γ (φ l k (q i y k f))), ← Finset.sum_add_distrib]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k < i
  · exact (eq_sub_iff_add_eq.mp ((hi k hk).2 γ (q i y k f))).symm
  · simp [hq k hk]

private def localized (C : ι → LeviChart) (S : Set V) (h : ∀ i, V → (C i).A)
    (i : ι) (U : V →ₗ[ℂ] Dist (C i).orb.almost) : Prop :=
  ∀ γ, γ ∈ S →
    (∀ x, U γ x = U γ ((C i).orb.ofCompact ((C i).orb.component (h i γ) x))) ∧
    ∀ f b, U γ ((C i).orb.ofCompact ((C i).orb.compact.classOf ((C i).height.compactCut b f))) =
      b (h i γ) * U γ ((C i).orb.ofCompact ((C i).orb.compact.classOf f))

private theorem diff_height (hc : WeightedConjugation C J φ δ q)
    (hh : WeightedHeights C J φ S h p) (i : ι)
    (hi : ∀ k, k < i → localized C S h k (I k)) (γ : V) (hγ : γ ∈ S)
    (f : SchwartzBruhat (C i).G) (b : (C i).A → ℂ) :
    diff (C := C) J φ I i γ ((C i).height.compactCut b f) =
      b (h i γ) * diff (C := C) J φ I i γ f := by
  rw [diff_val, diff_val, hh.2.1 i γ hγ, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k < i
  · obtain ⟨ht, hp⟩ := hh.2.2 k i hk
    have hs := (hi k hk γ hγ).1
    rw [hs (φ k i _), hs (φ k i f), component_multiplier _ _ _ _ ht,
      hp γ hγ, map_smul, map_smul, smul_eq_mul]
  · simp [hc.1 k i hk]

private theorem span_finite (M : LeviChart) (D : V →ₗ[ℂ] Distribution M.G)
    (hS : Submodule.span ℂ S = ⊤)
    (hf : ∀ γ, γ ∈ S → FiniteHeights M.height (D γ)) (γ : V) : FiniteHeights M.height (D γ) := by
  have hm : γ ∈ Submodule.span ℂ S := hS.symm ▸ (Submodule.mem_top : γ ∈ (⊤ : Submodule ℂ V))
  refine Submodule.span_induction (p := fun v _ => FiniteHeights M.height (D v)) hf ?_ ?_ ?_ hm
  · exact ⟨∅, fun f _ => by simp⟩
  · rintro v w _ _ ⟨A, ha⟩ ⟨B, hb⟩
    refine ⟨A ∪ B, fun f hx => ?_⟩
    rw [map_add, LinearMap.add_apply, ha f (fun y hy => hx y (Finset.mem_union_left B hy)),
      hb f (fun y hy => hx y (Finset.mem_union_right A hy)), add_zero]
  · rintro c v _ ⟨A, ha⟩
    exact ⟨A, fun f hx => by rw [map_smul, LinearMap.smul_apply, ha f hx, smul_zero]⟩

set_option maxHeartbeats 750000 in
private theorem one_step (hc : WeightedConjugation C J φ δ q)
    (hh : WeightedHeights C J φ S h p) (i : ι)
    (hi : ∀ k, k < i → WeightedRow C J φ I k ∧ localized C S h k (I k)) :
    ∃ U : V →ₗ[ℂ] Dist (C i).orb.almost, (∀ γ, FiniteComponents (C i).orb (U γ)) ∧
      (∀ γ f, U γ ((C i).orb.ofCompact ((C i).orb.compact.classOf f)) =
        diff (C := C) J φ I i γ f) ∧ localized C S h i U := by
  have hd := descent hc i (I := I) (fun k hk => (hi k hk).1)
  have hh' := diff_height hc hh i (I := I) (fun k hk => (hi k hk).2)
  have hz (γ : V) (hγ : γ ∈ S) (f : SchwartzBruhat (C i).G)
      (hf : ∀ y ∈ ({h i γ} : Finset (C i).A),
        (C i).height.compactCut (HeightChart.point y) f = 0) :
      diff (C := C) J φ I i γ f = 0 := by
    have e := hh' γ hγ f (HeightChart.point (h i γ))
    rw [hf _ (Finset.mem_singleton_self _), map_zero] at e
    simpa [HeightChart.point] using e.symm
  have hf := span_finite (C i) (diff (C := C) J φ I i) hh.1
    (fun γ hγ => ⟨{h i γ}, hz γ hγ⟩)
  obtain ⟨_, _, hex, hcut⟩ := equivariantLaws (C i).G (C i).A (C i).height
    (C i).Index (C i).orb V ι (fun k => (C k).orb.almost) (J i) (fun k => φ k i) I hd
  obtain ⟨U, hu, _⟩ := hex.mp hf
  have hr (γ : V) (f : SchwartzBruhat (C i).G) :
      U γ ((C i).orb.ofCompact ((C i).orb.compact.classOf f)) = diff (C := C) J φ I i γ f :=
    LinearMap.congr_fun (hu γ).2 ((C i).orb.compact.classOf f)
  refine ⟨U, fun γ => (hu γ).1, hr, fun γ hγ => ⟨fun x => ?_, fun f b => ?_⟩⟩
  · have e := hcut U hu γ {h i γ} (hz γ hγ) x
    rw [Finset.sum_singleton, ← (hu γ).2] at e
    exact e
  · rw [hr, hr]
    exact hh' γ hγ f b

private theorem diff_congr {I' : ∀ i, V →ₗ[ℂ] Dist (C i).orb.almost}
    (hc : WeightedConjugation C J φ δ q) (i : ι) (he : ∀ l, l < i → I l = I' l)
    (γ : V) (f : SchwartzBruhat (C i).G) :
    diff (C := C) J φ I i γ f = diff (C := C) J φ I' i γ f := by
  rw [diff_val, diff_val]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l < i
  · rw [he l hl]
  · simp [hc.1 l i hl]

set_option maxHeartbeats 750000 in
private theorem build_rows (hc : WeightedConjugation C J φ δ q)
    (hh : WeightedHeights C J φ S h p) (s : Finset ι)
    (down : ∀ i ∈ s, ∀ l, l < i → l ∈ s) :
    ∃ I, ∀ i ∈ s, WeightedRow C J φ I i ∧ localized C S h i (I i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i, his, hmax⟩ := Finset.exists_maximal hn
      have low (j : ι) (hj : j ∈ s) (k : ι) (hk : k < j) : k ∈ s.erase i := by
        refine Finset.mem_erase.mpr ⟨?_, down j hj k hk⟩
        rintro rfl
        exact hk.not_ge (hmax hj hk.le)
      obtain ⟨I, hi⟩ := ih (s.erase i) (Finset.erase_ssubset his)
        (fun j hj => low j (Finset.mem_of_mem_erase hj))
      obtain ⟨U, hu, hr, ht⟩ := one_step hc hh i (I := I) (fun k hk => hi k (low i his k hk))
      let I' := Function.update I i U
      have hu' (j : ι) (hj : j ∈ s.erase i) : I' j = I j :=
        Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
      refine ⟨I', fun j hj => ?_⟩
      have hd := diff_congr hc j (I := I') (I' := I) (fun k hk => hu' k (low j hj k hk))
      by_cases hji : j = i
      · subst j
        have he : I' i = U := Function.update_self _ _ _
        refine ⟨⟨by rw [he]; exact hu, fun γ f => ?_⟩, by rw [he]; exact ht⟩
        rw [← diff_val (C := C), hd, he, hr]
      · have hj' := Finset.mem_erase.mpr ⟨hji, hj⟩
        obtain ⟨⟨hf, he⟩, ht'⟩ := hi j hj'
        refine ⟨⟨by rw [hu' j hj']; exact hf, fun γ f => ?_⟩, by rw [hu' j hj']; exact ht'⟩
        rw [← diff_val (C := C), hd, hu' j hj', he, diff_val]
    · exact ⟨fun _ => 0, fun j hj => (hn ⟨j, hj⟩).elim⟩

private theorem unique_rows {I' : ∀ i, V →ₗ[ℂ] Dist (C i).orb.almost}
    (hc : WeightedConjugation C J φ δ q) (hi : ∀ i, WeightedRow C J φ I i)
    (hi' : ∀ i, WeightedRow C J φ I' i) : I = I' := by
  funext i
  induction i using (wellFounded_lt (α := ι)).induction with
  | h i ih =>
    apply LinearMap.ext
    intro γ
    apply ((hi i).1 γ).ext ((hi' i).1 γ)
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := (C i).orb.compact.kernel.mkQ_surjective x
    have hd := diff_congr hc i (I := I) (I' := I') ih γ f
    rw [diff_val, diff_val] at hd
    exact ((hi i).2 γ f).trans (hd.trans ((hi' i).2 γ f).symm)

theorem heightRecursionLaws : HeightRecursionLaws := by
  intro ι _ _ C V _ _ J φ Y δ q S h p hc hh
  obtain ⟨I, hi⟩ := build_rows hc hh Finset.univ (fun _ _ l _ => Finset.mem_univ l)
  have hr := fun i => (hi i (Finset.mem_univ i)).1
  exact ⟨I, hr, fun _ hi' => unique_rows hc hi' hr, fun i => (hi i (Finset.mem_univ i)).2⟩

end Langlands.Stabilization.Local.Weighted
