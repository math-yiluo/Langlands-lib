import Langlands.Combinatorics.OrbitCliqueEulerCharacteristicStatement
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Hom.Lattice
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

/-! # The clique Euler characteristic of the orbits of a contracting automorphism

This module proves `OrbitCliqueEulerCharacteristicStatement`. The proof removes vertices one at
a time from the clique complex of the orbit adjacency, each time a vertex whose link is a cone,
until a single vertex is left.
-/

noncomputable section

open Finset

namespace Langlands.Combinatorics

universe u v

/-! ### Alternating clique sums over subsets of a finite type -/

section Clique

variable {α : Type v} [Fintype α] [DecidableEq α] (adj : α → α → Prop)

open Classical in
/-- The alternating sum `∑ (-1)^(|S| - 1)` over the nonempty sets `S ⊆ W` whose distinct
elements are pairwise related. -/
def cliqueSum (W : Finset α) : ℤ :=
  ∑ S : Finset α,
    if S ⊆ W ∧ S.Nonempty ∧ (↑S : Set α).Pairwise adj then (-1 : ℤ) ^ (S.card - 1) else 0

theorem cliqueEulerCharacteristic_eq_cliqueSum :
    cliqueEulerCharacteristic adj = cliqueSum adj univ := by
  classical
  unfold cliqueEulerCharacteristic cliqueSum
  rw [Finset.sum_filter, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S.Nonempty ∧ (↑S : Set α).Pairwise adj
  · rw [ite_eq_left h, ite_eq_left ⟨Finset.subset_univ S, h⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]

theorem cliqueSum_singleton (x : α) : cliqueSum adj {x} = 1 := by
  classical
  unfold cliqueSum
  rw [Finset.sum_eq_single ({x} : Finset α)]
  · rw [ite_eq_left ⟨subset_rfl, singleton_nonempty x, by simp⟩]
    simp
  · intro S _ hS
    rw [ite_eq_right]
    rintro ⟨hsub, hne, -⟩
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · exact Finset.not_nonempty_empty hne
    · exact hS rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem neg_one_pow_pred_add (c : ℕ) (hc : 1 ≤ c) :
    (-1 : ℤ) ^ (c - 1) + (-1 : ℤ) ^ c = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Nat.add_sub_cancel_left, add_comm 1 k, pow_succ]
  ring

/-- **Removing a dominated vertex.** Let `adj` be symmetric. If `v ≠ w` are adjacent elements of `W` and every element
of `W` other than `v` and `w` that is adjacent to `v` is adjacent to `w`, then the link of `v`
in `W` is a cone with apex `w`, and removing `v` does not change the alternating clique sum. -/
theorem cliqueSum_erase_of_dominated (hsymm : ∀ a b, adj a b → adj b a) {W : Finset α}
    {v w : α} (hv : v ∈ W) (hw : w ∈ W) (hvw : v ≠ w) (hadj : adj v w)
    (hdom : ∀ u ∈ W, u ≠ v → u ≠ w → adj v u → adj w u) :
    cliqueSum adj W = cliqueSum adj (W.erase v) := by
  classical
  -- the cliques through `v`
  set T : Finset (Finset α) :=
    (univ : Finset (Finset α)).filter fun S => S ⊆ W ∧ v ∈ S ∧ (↑S : Set α).Pairwise adj
    with hT
  have hsplit : cliqueSum adj W =
      cliqueSum adj (W.erase v) + ∑ S ∈ T, (-1 : ℤ) ^ (S.card - 1) := by
    unfold cliqueSum
    rw [hT, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hvS : v ∈ S
    · have h1 : ¬ (S ⊆ W.erase v ∧ S.Nonempty ∧ (↑S : Set α).Pairwise adj) := by
        rintro ⟨h, -⟩
        exact (Finset.subset_erase.mp h).2 hvS
      rw [ite_eq_right h1, zero_add]
      by_cases h2 : S ⊆ W ∧ (↑S : Set α).Pairwise adj
      · rw [ite_eq_left ⟨h2.1, ⟨v, hvS⟩, h2.2⟩, ite_eq_left ⟨h2.1, hvS, h2.2⟩]
      · rw [ite_eq_right fun h => h2 ⟨h.1, h.2.2⟩, ite_eq_right fun h => h2 ⟨h.1, h.2.2⟩]
    · have h3 : ¬ (S ⊆ W ∧ v ∈ S ∧ (↑S : Set α).Pairwise adj) := fun h => hvS h.2.1
      rw [ite_eq_right h3, add_zero]
      by_cases h4 : S ⊆ W ∧ S.Nonempty ∧ (↑S : Set α).Pairwise adj
      · rw [ite_eq_left h4, ite_eq_left ⟨Finset.subset_erase.mpr ⟨h4.1, hvS⟩, h4.2⟩]
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 ⟨(Finset.subset_erase.mp h.1).1, h.2⟩]
  rw [hsplit, add_eq_left]
  -- toggle `w`
  refine Finset.sum_involution (fun S _ => if w ∈ S then S.erase w else insert w S)
    ?_ ?_ ?_ ?_
  · intro S hS
    rw [hT, Finset.mem_filter] at hS
    obtain ⟨-, -, hvS, -⟩ := hS
    by_cases hwS : w ∈ S
    · rw [ite_eq_left hwS, Finset.card_erase_of_mem hwS]
      have h2 : 2 ≤ S.card := by
        have : ({v, w} : Finset α) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hvS
          · rw [Finset.mem_singleton.mp hx]; exact hwS
        have := Finset.card_le_card this
        rwa [Finset.card_pair hvw] at this
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
      rw [hk, show 2 + k - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ]
      ring
    · rw [ite_eq_right hwS, Finset.card_insert_of_notMem hwS, Nat.add_sub_cancel]
      exact neg_one_pow_pred_add S.card (Finset.card_pos.mpr ⟨v, hvS⟩)
  · intro S _ _
    by_cases hwS : w ∈ S
    · rw [ite_eq_left hwS]
      intro h
      have := Finset.notMem_erase w S
      rw [h] at this
      exact this hwS
    · rw [ite_eq_right hwS]
      intro h
      exact hwS (h ▸ Finset.mem_insert_self w S)
  · intro S hS
    rw [hT, Finset.mem_filter] at hS ⊢
    obtain ⟨-, hSW, hvS, hcl⟩ := hS
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hwS : w ∈ S
    · rw [ite_eq_left hwS]
      refine ⟨(Finset.erase_subset w S).trans hSW, Finset.mem_erase.mpr ⟨hvw, hvS⟩, ?_⟩
      rw [Finset.coe_erase]
      exact hcl.mono Set.sdiff_subset
    · rw [ite_eq_right hwS]
      refine ⟨Finset.insert_subset hw hSW, Finset.mem_insert_of_mem hvS, ?_⟩
      rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hcl, fun b hb hwb => ?_⟩
      have hb' : b ∈ S := hb
      by_cases hbv : b = v
      · subst hbv
        exact ⟨hsymm _ _ hadj, hadj⟩
      · have hvb : adj v b := hcl hvS hb' (Ne.symm hbv)
        have hwb' : adj w b := hdom b (hSW hb') hbv (Ne.symm hwb) hvb
        exact ⟨hwb', hsymm _ _ hwb'⟩
  · intro S _
    by_cases hwS : w ∈ S
    · simp only [ite_eq_left hwS, Finset.notMem_erase, ite_false, Finset.insert_erase hwS]
    · simp only [ite_eq_right hwS, Finset.mem_insert_self, ite_true, Finset.erase_insert hwS]

end Clique

/-! ### Powers of a contracting order automorphism -/

section Powers

variable {P : Type u} [SemilatticeSup P] (σ : P ≃o P)

theorem zpow_add_apply (a b : ℤ) (x : P) : (σ ^ (a + b)) x = (σ ^ a) ((σ ^ b) x) := by
  rw [zpow_add, RelIso.mul_apply]

theorem zpow_zero_apply (x : P) : (σ ^ (0 : ℤ)) x = x := by
  rw [zpow_zero, RelIso.one_apply]

theorem zpow_one_apply (x : P) : (σ ^ (1 : ℤ)) x = σ x := by
  rw [zpow_one]

theorem zpow_neg_apply_zpow (k : ℤ) (x : P) : (σ ^ (-k)) ((σ ^ k) x) = x := by
  rw [← zpow_add_apply, neg_add_cancel, zpow_zero_apply]

theorem zpow_apply_sigma (k : ℤ) (x : P) : (σ ^ k) (σ x) = σ ((σ ^ k) x) := by
  rw [← zpow_one_apply σ x, ← zpow_add_apply, ← zpow_one_apply σ ((σ ^ k) x), ← zpow_add_apply,
    add_comm]

variable {σ}

theorem zpow_natCast_le_self (hσ : ∀ x, σ x < x) (n : ℕ) (x : P) : (σ ^ (n : ℤ)) x ≤ x := by
  induction n generalizing x with
  | zero => rw [Nat.cast_zero, zpow_zero_apply]
  | succ n ih =>
    rw [Nat.cast_succ, zpow_add_apply, zpow_one_apply]
    exact (ih (σ x)).trans (hσ x).le

theorem zpow_le_self (hσ : ∀ x, σ x < x) {k : ℤ} (hk : 0 ≤ k) (x : P) : (σ ^ k) x ≤ x := by
  lift k to ℕ using hk
  exact zpow_natCast_le_self hσ k x

theorem zpow_lt_self (hσ : ∀ x, σ x < x) {k : ℤ} (hk : 0 < k) (x : P) : (σ ^ k) x < x := by
  have : k = (k - 1) + 1 := by ring
  rw [this, zpow_add_apply, zpow_one_apply]
  exact (zpow_le_self hσ (by omega) (σ x)).trans_lt (hσ x)

theorem zpow_anti (hσ : ∀ x, σ x < x) {j k : ℤ} (hjk : j ≤ k) (x : P) :
    (σ ^ k) x ≤ (σ ^ j) x := by
  have : k = j + (k - j) := by ring
  rw [this, zpow_add_apply]
  exact (σ ^ j).monotone (zpow_le_self hσ (by omega) x)

/-- If `σ x < x` for every `x`, `L ≤ M` and `k ≥ 1`, then `σ^k L ≤ σ M`. -/
theorem zpow_le_sigma (hσ : ∀ x, σ x < x) {L M : P} (hLM : L ≤ M) {k : ℤ} (hk : 1 ≤ k) :
    (σ ^ k) L ≤ σ M :=
  ((σ ^ k).monotone hLM).trans (by rw [← zpow_one_apply σ M]; exact zpow_anti hσ hk M)

end Powers

/-! ### Orbits, normalized representatives and adjacency -/

section Orbits

variable {P : Type u} [SemilatticeSup P] {σ : P ≃o P}

local notation "mk" => Quotient.mk (orbitSetoid σ)

theorem mk_zpow (k : ℤ) (x : P) : mk ((σ ^ k) x) = mk x :=
  (Quotient.sound (show (orbitSetoid σ).r x ((σ ^ k) x) from ⟨k, rfl⟩)).symm

theorem mk_sigma (x : P) : mk (σ x) = mk x := by
  rw [← zpow_one_apply σ x, mk_zpow]

theorem exists_zpow_of_mk_eq {x y : P} (h : mk x = mk y) : ∃ k : ℤ, (σ ^ k) x = y :=
  Quotient.exact h

theorem orbitAdjacent_mk {x y : P} (h₁ : y < x) (h₂ : σ x < y) :
    OrbitAdjacent σ (mk x) (mk y) :=
  ⟨x, y, rfl, rfl, h₁, h₂⟩

theorem orbitAdjacent_symm {o o' : Quotient (orbitSetoid σ)} (h : OrbitAdjacent σ o o') :
    OrbitAdjacent σ o' o := by
  obtain ⟨x, y, rfl, rfl, h₁, h₂⟩ := h
  rw [← mk_sigma x]
  exact orbitAdjacent_mk h₂ (σ.lt_iff_lt.mpr h₁)

/-- An orbit adjacent to the orbit of `L` has a representative strictly between `σ L` and
`L`. -/
theorem exists_rep_of_orbitAdjacent {L : P} {o : Quotient (orbitSetoid σ)}
    (h : OrbitAdjacent σ (mk L) o) : ∃ y, mk y = o ∧ y < L ∧ σ L < y := by
  obtain ⟨x, y, hx, rfl, h₁, h₂⟩ := h
  obtain ⟨k, rfl⟩ := exists_zpow_of_mk_eq hx.symm
  refine ⟨(σ ^ (-k)) y, mk_zpow _ _, ?_, ?_⟩
  · have := (σ ^ (-k)).lt_iff_lt.mpr h₁
    rwa [zpow_neg_apply_zpow] at this
  · have := (σ ^ (-k)).lt_iff_lt.mpr h₂
    rwa [zpow_apply_sigma, zpow_neg_apply_zpow] at this

variable (σ) in
/-- `L` is normalized with respect to `M`: `L ≤ M` and `L ≰ σ M`. -/
def IsNormalized (M L : P) : Prop := L ≤ M ∧ ¬ L ≤ σ M

theorem exists_isNormalized (hσ : ∀ x, σ x < x) (harch : ∀ x y : P, ∃ k : ℕ, (σ ^ k) x ≤ y)
    (M x : P) : ∃ k : ℤ, IsNormalized σ M ((σ ^ k) x) := by
  classical
  have harch' : ∀ x y : P, ∃ k : ℕ, (σ ^ (k : ℤ)) x ≤ y := fun x y => by
    obtain ⟨k, hk⟩ := harch x y
    exact ⟨k, by rwa [zpow_natCast]⟩
  obtain ⟨k₀, hk₀⟩ := harch' x M
  obtain ⟨j, hj⟩ := harch' M x
  obtain ⟨lb, hlb, hmin⟩ := Int.exists_least_of_bdd (P := fun k : ℤ => (σ ^ k) x ≤ M)
    ⟨-(j : ℤ), fun z hz => by
      by_contra hlt
      have h1 : (σ ^ (z + j)) M ≤ M := by
        rw [zpow_add_apply]
        exact ((σ ^ z).monotone hj).trans hz
      have h2 : M < (σ ^ (z + j)) M := by
        have := zpow_lt_self hσ (k := -(z + j)) (by omega) ((σ ^ (z + j)) M)
        rwa [zpow_neg_apply_zpow] at this
      exact lt_irrefl M (h2.trans_le h1)⟩ ⟨k₀, hk₀⟩
  refine ⟨lb, hlb, fun h => ?_⟩
  have h1 : (σ ^ (lb - 1)) x ≤ M := by
    rw [← σ.le_iff_le, ← zpow_one_apply σ ((σ ^ (lb - 1)) x), ← zpow_add_apply,
      show (1 : ℤ) + (lb - 1) = lb by ring]
    exact h
  have := hmin _ h1
  omega

theorem isNormalized_unique (hσ : ∀ x, σ x < x) {M L : P} (hL : IsNormalized σ M L) {k : ℤ}
    (hk : IsNormalized σ M ((σ ^ k) L)) : k = 0 := by
  rcases lt_trichotomy k 0 with h | h | h
  · exfalso
    apply hL.2
    have := zpow_le_sigma hσ hk.1 (k := -k) (by omega)
    rwa [zpow_neg_apply_zpow] at this
  · exact h
  · exact absurd (zpow_le_sigma hσ hL.1 (by omega)) hk.2

end Orbits

/-! ### The removal argument -/

section Removal

variable {P : Type u} [SemilatticeSup P] {σ : P ≃o P} (hσ : ∀ x, σ x < x)
  (harch : ∀ x y : P, ∃ k : ℕ, (σ ^ k) x ≤ y) (M : P)

local notation "mk" => Quotient.mk (orbitSetoid σ)

include hσ harch in
theorem exists_normalized_rep (o : Quotient (orbitSetoid σ)) :
    ∃ L, mk L = o ∧ IsNormalized σ M L := by
  induction o using Quotient.inductionOn with
  | h x =>
    obtain ⟨k, hk⟩ := exists_isNormalized hσ harch M x
    exact ⟨_, mk_zpow k x, hk⟩

/-- The normalized representative of an orbit. -/
def normRep (o : Quotient (orbitSetoid σ)) : P :=
  (exists_normalized_rep hσ harch M o).choose

theorem mk_normRep (o : Quotient (orbitSetoid σ)) : mk (normRep hσ harch M o) = o :=
  (exists_normalized_rep hσ harch M o).choose_spec.1

theorem normRep_isNormalized (o : Quotient (orbitSetoid σ)) :
    IsNormalized σ M (normRep hσ harch M o) :=
  (exists_normalized_rep hσ harch M o).choose_spec.2

theorem normRep_mk {L : P} (hL : IsNormalized σ M L) : normRep hσ harch M (mk L) = L := by
  obtain ⟨k, hk⟩ := exists_zpow_of_mk_eq (mk_normRep hσ harch M (mk L))
  have := isNormalized_unique hσ (normRep_isNormalized hσ harch M (mk L)) (k := k)
    (by rw [hk]; exact hL)
  subst this
  rw [zpow_zero_apply] at hk
  exact hk

include harch in
theorem harch_zpow (x y : P) : ∃ k : ℕ, (σ ^ (k : ℤ)) x ≤ y := by
  obtain ⟨k, hk⟩ := harch x y
  exact ⟨k, by rwa [zpow_natCast]⟩

/-- The least `j` with `σ^j M ≤ L`. -/
def depth (L : P) : ℕ := by
  classical
  exact Nat.find (harch_zpow harch M L)

theorem depth_spec (L : P) : (σ ^ (depth harch M L : ℤ)) M ≤ L := by
  classical
  unfold depth
  convert Nat.find_spec (harch_zpow harch M L)

theorem depth_le {L : P} {j : ℕ} (h : (σ ^ (j : ℤ)) M ≤ L) : depth harch M L ≤ j := by
  classical
  unfold depth
  convert Nat.find_min' (harch_zpow harch M L) h

theorem not_le_of_lt_depth {L : P} {j : ℕ} (hj : j < depth harch M L) :
    ¬ (σ ^ (j : ℤ)) M ≤ L := fun h => absurd (depth_le harch M h) (not_le.mpr hj)

/-- The depth of an orbit: the depth of its normalized representative. -/
def orbitDepth (o : Quotient (orbitSetoid σ)) : ℕ :=
  depth harch M (normRep hσ harch M o)

theorem eq_of_orbitDepth_eq_zero {o : Quotient (orbitSetoid σ)} (h : orbitDepth hσ harch M o = 0) :
    o = mk M := by
  have h1 := depth_spec harch M (normRep hσ harch M o)
  have h2 := (normRep_isNormalized hσ harch M o).1
  unfold orbitDepth at h
  rw [h, Nat.cast_zero, zpow_zero_apply] at h1
  rw [← mk_normRep hσ harch M o, le_antisymm h2 h1]

variable [Fintype (Quotient (orbitSetoid σ))] [DecidableEq (Quotient (orbitSetoid σ))]

/-- The invariant of the removal: `W` is nonempty and contains every orbit whose depth is below
the depth of some element of `W`. -/
def RemovalInvariant (W : Finset (Quotient (orbitSetoid σ))) : Prop :=
  W.Nonempty ∧ ∀ o ∈ W, ∀ o', orbitDepth hσ harch M o' < orbitDepth hσ harch M o → o' ∈ W

theorem cliqueSum_eq_one_of_invariant (W : Finset (Quotient (orbitSetoid σ)))
    (hW : RemovalInvariant hσ harch M W) : cliqueSum (OrbitAdjacent σ) W = 1 := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
  obtain ⟨hne, hdown⟩ := hW
  set d := orbitDepth hσ harch M with hd
  by_cases hD : W.sup d = 0
  · -- only the orbit of `M` remains
    have : W = {mk M} := by
      refine (Finset.Nonempty.subset_singleton_iff hne).mp fun o ho => ?_
      have : d o = 0 := Nat.le_zero.mp (hD ▸ Finset.le_sup (f := d) ho)
      rw [Finset.mem_singleton]
      exact eq_of_orbitDepth_eq_zero hσ harch M this
    rw [this, cliqueSum_singleton]
  -- choose the vertex to remove
  set D := W.sup d with hDdef
  have hDpos : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD
  obtain ⟨o₀, ho₀, ho₀D⟩ := Finset.exists_mem_eq_sup W hne d
  set T := W.filter fun o => d o = D with hT
  have hTne : T.Nonempty := ⟨o₀, Finset.mem_filter.mpr ⟨ho₀, ho₀D.symm⟩⟩
  obtain ⟨v, hvT, hvmax⟩ := Finset.exists_maximalFor (normRep hσ harch M) T hTne
  obtain ⟨hvW, hvD⟩ := Finset.mem_filter.mp hvT
  set L := normRep hσ harch M v with hLdef
  have hLnorm : IsNormalized σ M L := normRep_isNormalized hσ harch M v
  have hLdepth : depth harch M L = D := hvD
  have hmkL : mk L = v := mk_normRep hσ harch M v
  -- the apex
  set E := (σ ^ (((D - 1 : ℕ)) : ℤ)) M with hE
  set A := L ⊔ E with hA
  have hEcast : (((D - 1 : ℕ)) : ℤ) = (D : ℤ) - 1 := by omega
  have hEM : E ≤ M := zpow_le_self hσ (by omega) M
  have hEL : ¬ E ≤ L := not_le_of_lt_depth harch M (by omega)
  have hAnorm : IsNormalized σ M A :=
    ⟨sup_le hLnorm.1 hEM, fun h => hLnorm.2 (le_sup_left.trans h)⟩
  have hLA : L < A := lt_of_le_of_ne le_sup_left fun h => hEL (h ▸ le_sup_right)
  have hσA : σ A = σ L ⊔ (σ ^ (D : ℤ)) M := by
    rw [hA, map_sup, hE, ← zpow_one_apply σ ((σ ^ _) M), ← zpow_add_apply, hEcast,
      add_sub_cancel]
  have hσDM : (σ ^ (D : ℤ)) M ≤ L := hLdepth ▸ depth_spec harch M L
  have hσAL : σ A < L := by
    refine lt_of_le_of_ne (hσA ▸ sup_le (hσ L).le hσDM) fun h => hLnorm.2 ?_
    rw [← h]
    exact σ.monotone hAnorm.1
  set w := mk A with hw
  have hdw : d w < D := by
    have : d w = depth harch M A := by
      rw [hd]; unfold orbitDepth; rw [hw, normRep_mk hσ harch M hAnorm]
    rw [this]
    exact lt_of_le_of_lt (depth_le harch M (le_sup_right : E ≤ A)) (by omega)
  have hwW : w ∈ W := hdown v hvW w (hvD ▸ hdw)
  have hvw : v ≠ w := by
    intro h
    rw [← h] at hdw
    exact absurd hvD (ne_of_lt hdw)
  have hadj : OrbitAdjacent σ v w := by
    rw [← hmkL, hw, ← mk_sigma A]
    exact orbitAdjacent_mk hσAL (σ.lt_iff_lt.mpr hLA)
  -- domination
  have hdom : ∀ u ∈ W, u ≠ v → u ≠ w → OrbitAdjacent σ v u → OrbitAdjacent σ w u := by
    intro u huW _ huw huv
    rw [← hmkL] at huv
    obtain ⟨y, hyu, hyL, hσLy⟩ := exists_rep_of_orbitAdjacent huv
    set N := normRep hσ harch M u with hN
    have hNnorm : IsNormalized σ M N := normRep_isNormalized hσ harch M u
    have hmkN : mk N = u := mk_normRep hσ harch M u
    have hdu : d u ≤ D := Finset.le_sup (f := d) huW
    obtain ⟨i, hi⟩ := exists_zpow_of_mk_eq (hmkN.trans hyu.symm)
    rcases lt_trichotomy i 0 with hi0 | rfl | hi0
    · exfalso
      apply hNnorm.2
      have := zpow_le_sigma hσ (hyL.le.trans hLnorm.1) (k := -i) (by omega)
      rwa [← hi, zpow_neg_apply_zpow] at this
    · rw [zpow_zero_apply] at hi
      subst hi
      have hdepth : depth harch M N = D := by
        refine le_antisymm hdu (hLdepth ▸ depth_le harch M ?_)
        exact (depth_spec harch M N).trans hyL.le
      have hσAN : σ A < N := by
        refine lt_of_le_of_ne (hσA ▸ sup_le hσLy.le (hdepth ▸ depth_spec harch M N))
          fun h => hNnorm.2 ?_
        rw [← h]
        exact σ.monotone hAnorm.1
      rw [← hyu, hw]
      exact orbitAdjacent_mk (hyL.trans hLA) hσAN
    · rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | hi2
      · rw [zpow_one_apply] at hi
        subst hi
        have hLN : L < N := σ.lt_iff_lt.mp hσLy
        have hduD : d u < D := by
          refine lt_of_le_of_ne hdu fun h => ?_
          have := hvmax (Finset.mem_filter.mpr ⟨huW, h⟩) hLN.le
          exact lt_irrefl L (hLN.trans_le this)
        have hEN : E ≤ N := by
          refine le_trans ?_ (depth_spec harch M N)
          exact zpow_anti hσ (by have : d u = depth harch M N := rfl; omega) M
        have hAN : A < N := by
          refine lt_of_le_of_ne (sup_le hLN.le hEN) fun h => huw ?_
          rw [← hmkN, ← h]
        apply orbitAdjacent_symm
        rw [← hmkN, hw]
        exact orbitAdjacent_mk hAN (hyL.trans hLA)
      · exfalso
        apply hLnorm.2
        have h1 : L < (σ ^ (i - 1)) N := by
          have := (σ ^ (-1 : ℤ)).lt_iff_lt.mpr hσLy
          rwa [← zpow_one_apply σ L, zpow_neg_apply_zpow, ← hi, ← zpow_add_apply,
            show (-1 : ℤ) + i = i - 1 by ring] at this
        exact h1.le.trans (zpow_le_sigma hσ hNnorm.1 (by omega))
  rw [cliqueSum_erase_of_dominated (OrbitAdjacent σ) (fun a b => orbitAdjacent_symm)
    hvW hwW hvw hadj hdom]
  refine ih _ (Finset.erase_ssubset hvW) ⟨⟨w, Finset.mem_erase.mpr ⟨hvw.symm, hwW⟩⟩, ?_⟩
  intro o ho o' ho'
  obtain ⟨hov, hoW⟩ := Finset.mem_erase.mp ho
  refine Finset.mem_erase.mpr ⟨fun h => ?_, hdown o hoW o' ho'⟩
  have hdo : d o ≤ D := Finset.le_sup (f := d) hoW
  rw [h] at ho'
  change d v < d o at ho'
  omega

end Removal

/-- **The orbit clique complex has Euler characteristic one.** For a nonempty join-semilattice
with a contracting order automorphism whose powers push every element below every other and have
finitely many orbits, the clique Euler characteristic of the orbit adjacency is `1`. -/
theorem orbitCliqueEulerCharacteristic : OrbitCliqueEulerCharacteristicStatement.{u} := by
  intro P _ hP σ hσ harch _
  classical
  obtain ⟨M⟩ := hP
  rw [cliqueEulerCharacteristic_eq_cliqueSum]
  refine cliqueSum_eq_one_of_invariant hσ harch M _ ⟨⟨Quotient.mk _ M, Finset.mem_univ _⟩,
    fun _ _ o' _ => Finset.mem_univ o'⟩

end Langlands.Combinatorics
