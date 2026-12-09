import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Bases adapted to a chain of subspaces

For a finite-dimensional vector space `V` of dimension `n` over a field and a finite chain `𝒲`
of subspaces, there is a basis `b : Fin n → V` such that every member of `𝒲` is spanned by an
initial segment of `b`, that is, equals `b.flag i` for some `i`.

The proof is by induction on `n`. If every member of `𝒲` is `0`, any basis works. Otherwise
choose a nonzero vector `y` in the smallest nonzero member, a complement `N` of the line through
`y`, and by induction a basis of `N` adapted to the traces `W ∩ N`. Putting `y` in front
(`Basis.mkFinCons`) gives the basis: every nonzero `W ∈ 𝒲` contains `y`, so
`W = ⟨y⟩ ⊕ (W ∩ N)` by the modular law.
-/

namespace Langlands.Algebra

open Module Submodule

universe u v

/-- The successor flag of `Basis.mkFinCons y bN` is the span of `y` and the image of the flag
of `bN`. -/
theorem mkFinCons_flag_succ {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]
    {n : ℕ} {N : Submodule k V} (y : V) (bN : Basis (Fin n) k N) {hli hsp} (i : Fin (n + 1)) :
    (Basis.mkFinCons y bN hli hsp).flag i.succ = (k ∙ y) ⊔ (bN.flag i).map N.subtype := by
  refine le_antisymm ((Basis.flag_le_iff _).2 fun j hj => ?_)
    (sup_le (Basis.span_singleton_le_mkFinCons_flag_succ i)
      (Basis.map_flag_le_mkFinCons_flag_succ i))
  rw [Basis.coe_mkFinCons]
  refine Fin.cases ?_ (fun j hj => ?_) j hj
  · intro _
    exact mem_sup_left (mem_span_singleton_self y)
  · refine mem_sup_right ⟨bN j, bN.self_mem_flag ?_, rfl⟩
    rw [Fin.castSucc_lt_iff_succ_le, Fin.succ_le_succ_iff] at hj
    rwa [Fin.castSucc_lt_iff_succ_le]

/-- **A basis adapted to a chain of subspaces.** Every finite chain of subspaces of an
`n`-dimensional vector space consists of flags `b.flag i` of a single basis `b`. -/
theorem exists_basis_flag_of_isChain {k : Type u} [Field k] :
    ∀ (n : ℕ) {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      finrank k V = n → ∀ 𝒲 : Finset (Submodule k V), IsChain (· ≤ ·) (𝒲 : Set (Submodule k V)) →
        ∃ b : Basis (Fin n) k V, ∀ W ∈ 𝒲, ∃ i, b.flag i = W := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hn 𝒲 _
    refine ⟨Module.finBasisOfFinrankEq k V hn, fun W _ => ⟨0, ?_⟩⟩
    rw [Basis.flag_zero]
    exact (Submodule.finrank_eq_zero.mp (le_antisymm
      (hn ▸ Submodule.finrank_le W) (Nat.zero_le _))).symm
  | succ n ih =>
    intro V _ _ _ hn 𝒲 h𝒲
    classical
    by_cases hbot : ∀ W ∈ 𝒲, W = ⊥
    · exact ⟨Module.finBasisOfFinrankEq k V hn, fun W hW => ⟨0, by rw [Basis.flag_zero, hbot W hW]⟩⟩
    push Not at hbot
    obtain ⟨W₀, hW₀, hW₀ne, hmin⟩ : ∃ W₀ ∈ 𝒲, W₀ ≠ ⊥ ∧
        ∀ W ∈ 𝒲, W ≠ ⊥ → finrank k W₀ ≤ finrank k W := by
      obtain ⟨W₀, hW₀, hmin⟩ := (𝒲.filter (· ≠ ⊥)).exists_min_image (fun W => finrank k W)
        (by obtain ⟨W, hW, hne⟩ := hbot; exact ⟨W, Finset.mem_filter.mpr ⟨hW, hne⟩⟩)
      obtain ⟨hW₀, hne⟩ := Finset.mem_filter.mp hW₀
      exact ⟨W₀, hW₀, hne, fun W hW hWne => hmin W (Finset.mem_filter.mpr ⟨hW, hWne⟩)⟩
    have hle : ∀ W ∈ 𝒲, W ≠ ⊥ → W₀ ≤ W := by
      intro W hW hWne
      rcases eq_or_ne W W₀ with rfl | hne
      · exact le_rfl
      rcases h𝒲 hW hW₀ hne with h | h
      · exact (Submodule.eq_of_le_of_finrank_le h (hmin W hW hWne)).symm.le
      · exact h
    obtain ⟨y, hyW₀, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₀ne
    obtain ⟨N, hN⟩ := Submodule.exists_isCompl (k ∙ y)
    have hNrank : finrank k N = n := by
      have := Submodule.finrank_add_eq_of_isCompl hN
      rw [finrank_span_singleton hy, hn] at this
      omega
    have hchain : IsChain (· ≤ ·)
        ((𝒲.image fun W => W.comap N.subtype : Finset (Submodule k N)) : Set (Submodule k N)) := by
      intro A hA B hB _
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hA hB
      obtain ⟨W, hW, rfl⟩ := hA
      obtain ⟨W', hW', rfl⟩ := hB
      rcases eq_or_ne W W' with rfl | hne
      · exact Or.inl le_rfl
      rcases h𝒲 hW hW' hne with h | h
      · exact Or.inl (Submodule.comap_mono h)
      · exact Or.inr (Submodule.comap_mono h)
    obtain ⟨bN, hbN⟩ := ih hNrank _ hchain
    have hli : ∀ (c : k), ∀ x ∈ N, c • y + x = 0 → c = 0 := by
      intro c x hx hcx
      have hmem : c • y ∈ (k ∙ y) ⊓ N := by
        refine ⟨smul_mem _ c (mem_span_singleton_self y), ?_⟩
        rw [eq_neg_of_add_eq_zero_left hcx]
        exact N.neg_mem hx
      rw [hN.inf_eq_bot, mem_bot] at hmem
      exact (smul_eq_zero.mp hmem).resolve_right hy
    have hsp : ∀ z : V, ∃ c : k, z + c • y ∈ N := by
      intro z
      have hz : z ∈ (k ∙ y) ⊔ N := by rw [hN.sup_eq_top]; exact mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hz
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp ha
      exact ⟨-c, by rwa [neg_smul, add_comm (c • y) b, add_neg_cancel_right]⟩
    refine ⟨Basis.mkFinCons y bN hli hsp, fun W hW => ?_⟩
    by_cases hWbot : W = ⊥
    · exact ⟨0, by rw [Basis.flag_zero, hWbot]⟩
    obtain ⟨i, hi⟩ := hbN _ (Finset.mem_image_of_mem _ hW)
    refine ⟨i.succ, ?_⟩
    rw [mkFinCons_flag_succ, hi, Submodule.map_comap_subtype,
      ← sup_inf_assoc_of_le N ((span_singleton_le_iff_mem y W).mpr (hle W hW hWbot hyW₀)),
      hN.sup_eq_top, top_inf_eq]

end Langlands.Algebra
