import Mathlib.LinearAlgebra.RootSystem.Base

/-! # Roots supported on a path of simple roots

A root datum with a base in which distinct simple roots pair nonpositively, and in which four
distinct simple roots form a path of the Dynkin diagram, has at least `2 * (r + 6)` roots,
where `r` is the number of simple roots (`two_mul_card_support_add_six_le`). -/

noncomputable section

namespace Langlands.LinearAlgebra.PathRootCount

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y) (b : P.Base)

/-- Some root is a combination of the simple roots with positive coefficients exactly at
the simple roots in `S`. -/
def HasPositiveRootOn (S : Finset ι) : Prop :=
  ∃ (r : ι) (c : ι → ℤ), P.root r = ∑ i ∈ b.support, c i • P.root i ∧
    (∀ i ∈ S, 0 < c i) ∧ ∀ i ∈ b.support, i ∉ S → c i = 0

variable {P b}

/-- A simple root is supported at itself. -/
theorem hasPositiveRootOn_singleton {i : ι} (hi : i ∈ b.support) :
    HasPositiveRootOn P b {i} := by
  classical
  refine ⟨i, fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
  · simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', ite_eq_left hi]
  · intro j hj
    simp [Finset.mem_singleton.mp hj]
  · intro j _ hj
    simpa using hj

/-- Reflecting a root supported on `S` in a simple root outside `S` that is linked to a
member of `S` gives a root supported on `S` together with that simple root. -/
theorem HasPositiveRootOn.insert [DecidableEq ι] {S : Finset ι}
    (hneg : ∀ i ∈ b.support, ∀ j ∈ b.support, i ≠ j → P.pairing i j ≤ 0)
    (hS : S ⊆ b.support) (h : HasPositiveRootOn P b S) {i j : ι} (hi : i ∈ S)
    (hj : j ∈ b.support) (hjS : j ∉ S) (hij : P.pairing i j ≠ 0) :
    HasPositiveRootOn P b (insert j S) := by
  obtain ⟨r, c, hr, hpos, hzero⟩ := h
  have hcj : c j = 0 := hzero j hj hjS
  have hpair : P.pairing r j = ∑ l ∈ b.support, c l * P.pairing l j := by
    rw [← P.root_coroot_eq_pairing, hr, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.map_smul₂, P.root_coroot_eq_pairing, smul_eq_mul]
  have hterm : ∀ l ∈ b.support, c l * P.pairing l j ≤ 0 := by
    intro l hl
    by_cases hlS : l ∈ S
    · exact mul_nonpos_of_nonneg_of_nonpos (hpos l hlS).le
        (hneg l hl j hj fun h => hjS (h ▸ hlS))
    · rw [hzero l hl hlS, zero_mul]
  have hm : P.pairing r j < 0 := by
    rw [hpair]
    have hlt : c i * P.pairing i j < 0 :=
      mul_neg_of_pos_of_neg (hpos i hi)
        (lt_of_le_of_ne (hneg i (hS hi) j hj fun h => hjS (h ▸ hi)) hij)
    have := Finset.sum_lt_sum hterm ⟨i, hS hi, hlt⟩
    rwa [Finset.sum_const_zero] at this
  refine ⟨P.reflectionPerm j r, fun l => if l = j then -P.pairing r j else c l, ?_, ?_, ?_⟩
  · beta_reduce
    rw [P.root_reflectionPerm, P.reflection_apply_root, hr]
    have hsplit : ∀ l ∈ b.support, (if l = j then -P.pairing r j else c l) • P.root l =
        c l • P.root l + (if l = j then (-P.pairing r j) • P.root l else 0) := by
      intro l _
      by_cases hl : l = j
      · rw [ite_eq_left hl, ite_eq_left hl, hl, hcj, zero_smul, zero_add]
      · rw [ite_eq_right hl, ite_eq_right hl, add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hj,
      neg_smul, sub_eq_add_neg]
  · intro l hl
    rcases Finset.mem_insert.mp hl with hlj | hlS
    · beta_reduce
      rw [ite_eq_left hlj]
      exact neg_pos.mpr hm
    · beta_reduce
      rw [ite_eq_right (fun h : l = j => hjS (h ▸ hlS))]
      exact hpos l hlS
  · intro l hl hlS
    rw [Finset.mem_insert, not_or] at hlS
    beta_reduce
    rw [ite_eq_right hlS.1]
    exact hzero l hl hlS.2

/-- Distinct supports give distinct positive roots, and their negatives are further
roots. -/
theorem two_mul_card_le_card [Finite ι] (𝒜 : Finset (Finset ι))
    (h𝒜 : ∀ S ∈ 𝒜, S ⊆ b.support ∧ S.Nonempty ∧ HasPositiveRootOn P b S) :
    2 * 𝒜.card ≤ Nat.card ι := by
  classical
  choose r c hr hpos hzero using fun S : 𝒜 => (h𝒜 S.1 S.2).2.2
  have hnn : ∀ (S : 𝒜), ∀ l ∈ b.support, 0 ≤ c S l := by
    intro S l hl
    by_cases hlS : l ∈ S.1
    · exact (hpos S l hlS).le
    · exact (hzero S l hl hlS).ge
  have hmem : ∀ (S : 𝒜) (l : ι), l ∈ S.1 ↔ l ∈ b.support ∧ 0 < c S l := by
    intro S l
    refine ⟨fun h => ⟨(h𝒜 S.1 S.2).1 h, hpos S l h⟩, fun h => ?_⟩
    by_contra hlS
    exact h.2.ne' (hzero S l h.1 hlS)
  let f : 𝒜 × Bool → ι := fun x => if x.2 then r x.1 else P.reflectionPerm (r x.1) (r x.1)
  let sgn : Bool → ℤ := fun s => if s then 1 else -1
  have hf : ∀ x : 𝒜 × Bool,
      P.root (f x) = ∑ l ∈ b.support, (sgn x.2 * c x.1 l) • P.root l := by
    rintro ⟨S, s⟩
    cases s
    · change P.root (P.reflectionPerm (r S) (r S)) = ∑ l ∈ b.support, (-1 * c S l) • P.root l
      rw [P.root_reflectionPerm, P.reflection_apply_self, hr S, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [neg_one_mul, neg_smul]
    · change P.root (r S) = ∑ l ∈ b.support, (1 * c S l) • P.root l
      rw [hr S]
      exact Finset.sum_congr rfl fun l _ => by rw [one_mul]
  have hinj : Function.Injective f := by
    rintro ⟨S, s⟩ ⟨S', s'⟩ hxy
    have hcoef : ∀ l ∈ b.support, sgn s * c S l = sgn s' * c S' l := by
      have h := (hf (S, s)).symm.trans ((congrArg P.root hxy).trans (hf (S', s')))
      exact linearIndepOn_finset_iffₛ.mp b.linearIndepOn_root _ _ h
    have hss : s = s' := by
      cases s <;> cases s'
      · rfl
      · exfalso
        obtain ⟨l, hl⟩ := (h𝒜 S'.1 S'.2).2.1
        have h1 := hcoef l ((h𝒜 S'.1 S'.2).1 hl)
        have h2 := hpos S' l hl
        have h3 := hnn S l ((h𝒜 S'.1 S'.2).1 hl)
        change -1 * c S l = 1 * c S' l at h1
        omega
      · exfalso
        obtain ⟨l, hl⟩ := (h𝒜 S.1 S.2).2.1
        have h1 := hcoef l ((h𝒜 S.1 S.2).1 hl)
        have h2 := hpos S l hl
        have h3 := hnn S' l ((h𝒜 S.1 S.2).1 hl)
        change 1 * c S l = -1 * c S' l at h1
        omega
      · rfl
    subst hss
    have hc : ∀ l ∈ b.support, c S l = c S' l := by
      intro l hl
      have h1 := hcoef l hl
      cases s
      · change -1 * c S l = -1 * c S' l at h1
        omega
      · change 1 * c S l = 1 * c S' l at h1
        omega
    have hSS : S = S' := by
      apply Subtype.ext
      ext l
      rw [hmem S l, hmem S' l]
      exact and_congr_right fun hl => by rw [hc l hl]
    rw [hSS]
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
    Fintype.card_bool] at hcard
  omega

/-- A root datum whose distinct simple roots pair nonpositively and which has a path of four
distinct simple roots has at least `2 * (r + 6)` roots, where `r` is the number of simple
roots. -/
theorem two_mul_card_support_add_six_le [Finite ι]
    (hneg : ∀ i ∈ b.support, ∀ j ∈ b.support, i ≠ j → P.pairing i j ≤ 0)
    (v : Fin 4 → ι) (hv : Function.Injective v) (hmem : ∀ k, v k ∈ b.support)
    (hadj : ∀ k : Fin 3, P.pairing (v k.succ) (v k.castSucc) ≠ 0) :
    2 * (b.support.card + 6) ≤ Nat.card ι := by
  classical
  have hne : ∀ {k l : Fin 4}, k ≠ l → v k ≠ v l := fun h => hv.ne h
  have h3 : HasPositiveRootOn P b {v 3} := hasPositiveRootOn_singleton (hmem 3)
  have h2 : HasPositiveRootOn P b {v 2} := hasPositiveRootOn_singleton (hmem 2)
  have h1 : HasPositiveRootOn P b {v 1} := hasPositiveRootOn_singleton (hmem 1)
  have hsub : ∀ T : Finset (Fin 4), T.image v ⊆ b.support := by
    intro T x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact hmem k
  have h23 : HasPositiveRootOn P b {v 2, v 3} :=
    h3.insert hneg (by simpa using hsub {3}) (Finset.mem_singleton_self _) (hmem 2)
      (by simpa using hne (by decide : (2 : Fin 4) ≠ 3)) (hadj 2)
  have h12 : HasPositiveRootOn P b {v 1, v 2} :=
    h2.insert hneg (by simpa using hsub {2}) (Finset.mem_singleton_self _) (hmem 1)
      (by simpa using hne (by decide : (1 : Fin 4) ≠ 2)) (hadj 1)
  have h01 : HasPositiveRootOn P b {v 0, v 1} :=
    h1.insert hneg (by simpa using hsub {1}) (Finset.mem_singleton_self _) (hmem 0)
      (by simpa using hne (by decide : (0 : Fin 4) ≠ 1)) (hadj 0)
  have h123 : HasPositiveRootOn P b {v 1, v 2, v 3} :=
    h23.insert hneg (by simpa using hsub {2, 3}) (Finset.mem_insert_self _ _) (hmem 1)
      (by simp [hne (by decide : (1 : Fin 4) ≠ 2), hne (by decide : (1 : Fin 4) ≠ 3)])
      (hadj 1)
  have h012 : HasPositiveRootOn P b {v 0, v 1, v 2} :=
    h12.insert hneg (by simpa using hsub {1, 2}) (Finset.mem_insert_self _ _) (hmem 0)
      (by simp [hne (by decide : (0 : Fin 4) ≠ 1), hne (by decide : (0 : Fin 4) ≠ 2)])
      (hadj 0)
  have h0123 : HasPositiveRootOn P b {v 0, v 1, v 2, v 3} :=
    h123.insert hneg (by simpa using hsub {1, 2, 3}) (Finset.mem_insert_self _ _) (hmem 0)
      (by simp [hne (by decide : (0 : Fin 4) ≠ 1), hne (by decide : (0 : Fin 4) ≠ 2),
        hne (by decide : (0 : Fin 4) ≠ 3)])
      (hadj 0)
  let ve : Fin 4 ↪ ι := ⟨v, hv⟩
  let ℬ : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}, {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}}
  have hℬcard : ℬ.card = 6 := by decide
  have hℬtwo : ∀ T ∈ ℬ, 2 ≤ T.card := by decide
  let 𝒮 : Finset (Finset ι) := b.support.map ⟨fun i => {i}, Finset.singleton_injective⟩
  let 𝒯 : Finset (Finset ι) := ℬ.map (Finset.mapEmbedding ve).toEmbedding
  have hdisj : Disjoint 𝒮 𝒯 := by
    rw [Finset.disjoint_left]
    intro S hS hT
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hS
    obtain ⟨T, hT, hTS⟩ := Finset.mem_map.mp hT
    have h2 := hℬtwo T hT
    have hc := congrArg Finset.card hTS
    change (T.map ve).card = ({i} : Finset ι).card at hc
    rw [Finset.card_map, Finset.card_singleton] at hc
    omega
  have hcard : (𝒮 ∪ 𝒯).card = b.support.card + 6 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hℬcard]
  rw [← hcard]
  refine two_mul_card_le_card (P := P) (b := b) (𝒮 ∪ 𝒯) fun S hS => ?_
  rcases Finset.mem_union.mp hS with hS | hS
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hS
    exact ⟨Finset.singleton_subset_iff.mpr hi, Finset.singleton_nonempty i,
      hasPositiveRootOn_singleton hi⟩
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_map.mp hS
    change T ∈ ℬ at hT
    change T.map ve ⊆ b.support ∧ (T.map ve).Nonempty ∧ HasPositiveRootOn P b (T.map ve)
    have hTne : T.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le two_pos (hℬtwo T hT))
    refine ⟨?_, hTne.map, ?_⟩
    · rw [Finset.map_eq_image]
      exact hsub T
    · simp only [ℬ, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Finset.map_insert, Finset.map_singleton, ve, Function.Embedding.coeFn_mk] <;>
        assumption

end Langlands.LinearAlgebra.PathRootCount
