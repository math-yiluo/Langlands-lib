import Langlands.Representation.Archimedean.FiniteIndexUnitaryRestrictionCompleteStatement
import Langlands.Representation.Archimedean.FiniteIndexUnitaryGeneration

/-! # Irreducible constituents of unitary restriction at finite index -/

set_option autoImplicit false

namespace Langlands.Archimedean

open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (H : Subgroup G) (π : G →* (E →L[ℂ] E))
  (hunit : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)

omit [CompleteSpace E] in
include hunit in
private theorem orthogonal_invariant (M : Submodule ℂ E)
    (hM : ∀ g ∈ H, ∀ x ∈ M, π g x ∈ M) :
    ∀ g ∈ H, ∀ x ∈ Mᗮ, π g x ∈ Mᗮ := by
  intro g hg x hx
  refine (M.mem_orthogonal _).2 fun y hy => ?_
  have h := (M.mem_orthogonal x).1 hx (π g⁻¹ y) (hM _ (H.inv_mem hg) _ hy)
  have he : π g (π g⁻¹ y) = y := by
    change (π g * π g⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← hunit g, he] at h
  exact h

include hunit in
private theorem stabilizes_of_finiteIndex [TopologicalSpace G] [Finite (G ⧸ H)]
    (hirr : IsTopologicallyIrreducible π)
    (C : ℕ → Submodule ℂ E) (hclosed : ∀ n, IsClosed (C n : Set E))
    (hstable : ∀ n, ∀ g ∈ H, ∀ x ∈ C n, π g x ∈ C n) (hanti : Antitone C) :
    ∃ n, C n = ⨅ m, C m := by
  let I := ⨅ n, C n
  have hI : IsClosed (I : Set E) := by
    simpa only [I, Submodule.coe_iInf] using isClosed_iInter hclosed
  have hIstable : ∀ g ∈ H, ∀ x ∈ I, π g x ∈ I := by
    intro g hg x hx
    exact (Submodule.mem_iInf C).mpr fun n => hstable n g hg x (iInf_le C n hx)
  let D (n : ℕ) := Iᗮ ⊓ C n
  let W (n : ℕ) := (D n)ᗮ
  have hDclosed (n : ℕ) : IsClosed (D n : Set E) := I.isClosed_orthogonal.inter (hclosed n)
  have hDstable (n : ℕ) : ∀ g ∈ H, ∀ x ∈ D n, π g x ∈ D n := fun g hg x hx =>
    ⟨orthogonal_invariant H π hunit I hIstable g hg x hx.1, hstable n g hg x hx.2⟩
  have hWmono : Monotone W := fun _ _ hle => Submodule.orthogonal_le (inf_le_inf_left _ (hanti hle))
  have hdouble (n : ℕ) : (W n)ᗮ = D n := by
    change (D n)ᗮᗮ = D n
    rw [Submodule.orthogonal_orthogonal_eq_closure, (hDclosed n).submodule_topologicalClosure_eq]
  have horth : (iSup W)ᗮ = ⊥ := by
    rw [← Submodule.iInf_orthogonal]
    simp only [hdouble, D, ← inf_iInf]
    change Iᗮ ⊓ I = ⊥
    rw [inf_comm, Submodule.inf_orthogonal_eq_bot]
  have hdense : Dense (⋃ n, (W n : Set E)) := by
    rw [← Submodule.coe_iSup_of_directed W hWmono.directed_le,
      Submodule.dense_iff_topologicalClosure_eq_top,
      ← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
  obtain ⟨T, hT, hgen⟩ := isFinitelyGeneratedAtFiniteIndex π hunit H hirr hdense
  have hdir : Directed (· ⊆ ·) (fun n => (W n : Set E)) := hWmono.directed_le
  obtain ⟨n, hn⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion hT
  have hw : W n = ⊤ :=
    hgen (W n) (D n).isClosed_orthogonal (orthogonal_invariant H π hunit (D n) (hDstable n)) hn
  have hd0 : D n = ⊥ := by rw [← hdouble n, hw, Submodule.top_orthogonal_eq_bot]
  let : CompleteSpace I := hI.completeSpace_coe
  have hsum : I ⊔ D n = C n :=
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (iInf_le C n)
  exact ⟨n, by simpa only [hd0, sup_bot_eq] using hsum.symm⟩

/-- Finite generation at finite index rules out an infinite strictly descending
chain of closed invariant subspaces of the restricted action. -/
theorem finiteIndexUnitaryRestriction :
    FiniteIndexUnitaryRestrictionCompleteStatement (G := G) (E := E) := by
  classical
  intro _ H _ π hunit hirr
  let : Nontrivial E := hirr.1
  let P (M : Submodule ℂ E) : Prop :=
    M ≠ ⊥ ∧ IsClosed (M : Set E) ∧ ∀ g ∈ H, ∀ x ∈ M, π g x ∈ M
  have hmin : ∃ M, P M ∧ ∀ N, P N → N ≤ M → M ≤ N := by
    by_contra! h
    have hstep (M : {M // P M}) : ∃ N : {M // P M}, (N : Submodule ℂ E) < M := by
      obtain ⟨N, hN, hle, hnot⟩ := h M M.property
      exact ⟨⟨N, hN⟩, lt_of_le_not_ge hle hnot⟩
    choose next hnext using hstep
    let M : ℕ → {M // P M} :=
      Nat.rec ⟨⊤, top_ne_bot, by simp, fun _ _ _ _ => Submodule.mem_top⟩ (fun _ x => next x)
    let C (n : ℕ) : Submodule ℂ E := (M n).val
    have hlt (n : ℕ) : C (n + 1) < C n := hnext (M n)
    have hanti : Antitone C := antitone_nat_of_succ_le fun n => (hlt n).le
    obtain ⟨n, hn⟩ := stabilizes_of_finiteIndex H π hunit hirr C
      (fun n => (M n).property.2.1) (fun n => (M n).property.2.2) hanti
    exact (hlt n).not_ge (by rw [hn]; exact iInf_le C (n + 1))
  obtain ⟨M, ⟨hne, hclosed, hstable⟩, hminimal⟩ := hmin
  have hM (h : H) (x : M) : π (h : G) x ∈ M := hstable h h.property x x.property
  refine ⟨M, hclosed, hM, Submodule.nontrivial_iff_ne_bot.mpr hne, ?_⟩
  intro N hN hNstable
  let U := N.map M.subtype
  have hUle : U ≤ M := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hUclosed : IsClosed (U : Set E) :=
    hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ hN
  have hUstable : ∀ g ∈ H, ∀ x ∈ U, π g x ∈ U := by
    rintro g hg _ ⟨x, hx, rfl⟩
    exact ⟨_, hNstable ⟨g, hg⟩ x hx, rfl⟩
  have hinj : Function.Injective (Submodule.map M.subtype) :=
    Submodule.map_injective_of_injective M.injective_subtype
  by_cases hU : U = ⊥
  · exact Or.inl (hinj (by simpa only [Submodule.map_bot] using hU))
  · have heq : U = M := le_antisymm hUle (hminimal U ⟨hU, hUclosed, hUstable⟩ hUle)
    exact Or.inr (hinj (by simpa only [Submodule.map_top, Submodule.range_subtype] using heq))

end Langlands.Archimedean
