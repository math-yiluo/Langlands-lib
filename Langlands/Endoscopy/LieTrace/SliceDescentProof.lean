import Langlands.Endoscopy.LieTrace.SliceDescent
import Langlands.Endoscopy.LieTrace.CosetDescentProof

/-! # From slice geometry to an identity on coset tests -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis Set Filter
open scoped _root_.Topology
universe u v

namespace SliceAt
variable {V : Type u} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {I : Type v} (D : I → Module.Dual ℂ (SchwartzBruhat V))
  {Γ : Set (V ≃ₜ+ V)} {d : ℕ → V ≃ₜ+ V} {r : V → ℕ}

lemma shift (M : CosetLevel V) (x m : V) (hm : m ∈ M.group) :
    cosetValues D M (x + m) = cosetValues D M x := by
  unfold cosetValues
  refine congrArg (LinearMap.pi D) ?_
  apply Hecke.TestFunction.ext
  intro y
  have he : QuotientAddGroup.mk' M.group m = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hm
  have he' : QuotientAddGroup.mk' M.group (x + m) = QuotientAddGroup.mk' M.group x := by
    rw [map_add, he, add_zero]
  rw [latticeCosetTest_apply, latticeCosetTest_apply, he']

/-- Thicken the part outside the neighborhood within the lower strata. Small
translations can then be made uniformly over the whole compact set. -/
lemma thicken [LocallyCompactSpace V] {z : V} {U C A : Set V}
    (hu : U ∈ 𝓝 z) (hC : IsCompact C) (hA : IsOpen A)
    (hCA : ∀ c ∈ C, c = z ∨ c ∈ A) :
    ∃ K : Set V, IsCompact K ∧ K ⊆ A ∧ ∀ᶠ t in 𝓝 (0 : V), ∀ c ∈ C, c + t ∈ U ∪ K := by
  have hsub : C \ interior U ⊆ A := by
    rintro c ⟨hc, hn⟩
    exact (hCA c hc).resolve_left fun he => hn (he.symm ▸ mem_interior_iff_mem_nhds.mpr hu)
  obtain ⟨K, hK, hCK, hKA⟩ := exists_compact_between (hC.diff isOpen_interior) hA hsub
  let T : Set (V × V) := (fun p => p.1 + p.2) ⁻¹' (interior U ∪ interior K)
  have hT : IsOpen T := (isOpen_interior.union isOpen_interior).preimage continuous_add
  have hCT : C ×ˢ {(0 : V)} ⊆ T := by
    rintro ⟨c, t⟩ ⟨hc, ht⟩
    change t = 0 at ht
    change c + t ∈ interior U ∪ interior K
    rw [ht, add_zero]
    exact or_iff_not_imp_left.mpr fun hn => hCK ⟨hc, hn⟩
  obtain ⟨P, Q, _, hQ, hP, hq, hpq⟩ := generalized_tube_lemma hC isCompact_singleton hT hCT
  refine ⟨K, hK, hKA, ?_⟩
  filter_upwards [hQ.mem_nhds (hq (mem_singleton 0))] with t ht c hc
  exact union_subset_union interior_subset interior_subset
    (hpq (show (c, t) ∈ P ×ˢ Q from ⟨hP hc, ht⟩))

lemma divide_card {Q : Type u} [Fintype Q] [Nonempty Q]
    (W : Submodule ℂ (I → ℂ)) (v : I → ℂ) (h : (∑ _ : Q, v) ∈ W) : v ∈ W := by
  have hn : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at h
  simpa only [inv_smul_smul₀ hn] using W.smul_mem (Fintype.card Q : ℂ)⁻¹ h

private lemma recurrence [LocallyCompactSpace V]
    (hs : ∀ n x, d (n + 1) x = d 1 (d n x))
    (hd : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0))
    (hc : ∀ g ∈ Γ, ∀ n x, d n (g x) = g (d n x))
    (hv : ∀ g ∈ Γ, ∀ M N : CosetLevel V, g '' (M.group : Set V) = N.group →
      ∀ x, cosetValues D M x = cosetValues D N (g x))
    {z : V} (ho : IsOpen {w | w ≠ 0 ∧ r w < r z}) {L : CosetLevel V}
    (h : SliceAt Γ d r z L) :
    ∃ (M : CosetLevel V) (U K : Set V), M.group ≤ L.group ∧ U ∈ 𝓝 z ∧ IsCompact U ∧
      IsCompact K ∧ (∀ w ∈ K, w ≠ 0 ∧ r w < r z) ∧
      ∀ᶠ n in atTop, ∀ x, d (n + 1) x ∈ U →
        cosetValues D M x ∈ Submodule.span ℂ (cosetValues D M '' (d n ⁻¹' (U ∪ K))) := by
  classical
  obtain ⟨M, E, E', g, S, hML, hME, hME', hg, hEE', hS, hreach, hmove, hexit⟩ := h
  obtain ⟨U, hu, hU, hUc⟩ := LocallyCompactSpace.local_compact_nhds z _ hreach
  let f := fun y => (d 1).symm (g y)
  have hf : Continuous f := (d 1).symm.continuous.comp g.continuous
  obtain ⟨K, hK, hKA, ht⟩ := thicken hu (hS.image hf) ho (by
    rintro _ ⟨s, hss, rfl⟩
    exact hexit s hss)
  refine ⟨M, U, K, hML, hu, hUc, hK, fun _ hw => hKA hw, ?_⟩
  obtain ⟨Q, hQ, hnQ, a, ha, hsum⟩ := CosetDescent.sum_refinement D E M hME
  obtain ⟨R, hR, _, b, _, hsum'⟩ := CosetDescent.sum_refinement D E' M hME'
  have hleft : ∀ᶠ n in atTop, ∀ i : Q, ∀ s ∈ S, ∃ k, LevelSymmetry Γ M k ∧
      ∃ m ∈ M.group, k s = s + d (n + 1) (a i + m) :=
    eventually_all.mpr fun i => hmove (a i) (ha i)
  have hright : ∀ᶠ n in atTop, ∀ j : R, ∀ c ∈ f '' S, c + d n (b j) ∈ U ∪ K :=
    eventually_all.mpr fun j => (hd (b j)).eventually ht
  filter_upwards [hleft, hright] with n hl hr x hx
  obtain ⟨k, hk, hks⟩ := hU hx
  let y := k x
  have hy : d (n + 1) y ∈ S := (hc k hk.1 _ _).symm ▸ hks
  have hav : cosetValues D E y = ∑ _ : Q, cosetValues D M y := by
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨l, hl', m, hm, heq⟩ := hl i _ hy
    have hey : l y = y + a i + m := by
      apply (d (n + 1)).injective
      rw [hc l hl'.1, heq, add_assoc, ← map_add]
    rw [← shift D M (y + a i) m hm, ← hey, ← hv l hl'.1 M M hl'.2]
  rw [hv k hk.1 M M hk.2 x]
  apply divide_card (Q := Q)
  rw [← hav, hv g hg E E' hEE', hsum']
  apply Submodule.sum_mem
  intro j _
  apply Submodule.subset_span
  refine ⟨g y + b j, ?_, rfl⟩
  change d n (g y + b j) ∈ U ∪ K
  rw [map_add]
  apply hr
  refine ⟨d (n + 1) y, hy, ?_⟩
  change (d 1).symm (g (d (n + 1) y)) = d n (g y)
  rw [← hc g hg, hs n (g y), ContinuousAddEquiv.symm_apply_apply]

end SliceAt

theorem sliceDescent : SliceDescentStatement.{u,v} := by
  intro V _ _ _ _ I D Γ d r hs hd hc hv hzero ho hslice z hz L
  rcases (Nat.eq_zero_or_pos (r z)) with hr | hr
  · obtain ⟨P, hp, he⟩ := hzero z hz hr L
    obtain ⟨U, hu, hU, hUc⟩ := LocallyCompactSpace.local_compact_nhds z P hp
    refine ⟨L, U, ∅, le_rfl, hu, hUc, isCompact_empty, fun _ h => h.elim, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    rw [hN (n + 1) (Nat.le_succ_of_le hn) x (hU hx)]
    exact Submodule.zero_mem _
  · exact SliceAt.recurrence D hs hd hc hv (ho z hz hr) (hslice z hz hr L)

end Langlands.Endoscopy.LieTrace
