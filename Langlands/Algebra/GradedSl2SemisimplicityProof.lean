import Langlands.Algebra.GradedSl2
import Mathlib.Tactic.Ring

/-! # Stable complements for bounded graded sl₂ actions -/

universe u v

namespace Langlands.Algebra

namespace GradedSl2Strings

open Submodule

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {A : ℤ → Submodule k V} {E F : Module.End k V} {d : ℕ} {n : ℤ} {x : V}
  {T : Submodule k V}

private lemma small_cast (hc : ringChar k = 0 ∨ 2 * d < ringChar k)
    (a : ℤ) (ha : 0 < a) (hb : a ≤ 2 * d) : (a : k) ≠ 0 := by
  have hn : 0 < a.toNat := by omega
  have he : (a : k) = (a.toNat : k) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha.le]
  rw [he, Ne, ringChar.spec]
  intro h
  rcases hc with hc | hc
  · rw [hc, zero_dvd_iff] at h
    omega
  · have := Nat.le_of_dvd hn h
    omega

private lemma stable_pow (h : T.map F ≤ T) (hx : x ∈ T) (r : ℕ) : (F ^ r) x ∈ T := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact h ⟨_, ih, rfl⟩

variable (g : IsGradedSl2 A E F d) (hc : ringChar k = 0 ∨ 2 * d < ringChar k)

include g

private lemma lower_pow (hx : x ∈ A n) (r : ℕ) : (F ^ r) x ∈ A (n - r) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← sub_sub]
    exact g.lower _ _ ih

private lemma raise_pow (hx : x ∈ A n) (r : ℕ) : (E ^ r) x ∈ A (n + r) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← add_assoc]
    exact g.raise _ _ ih

/-- Commute the raising operator past successive lowering operators. -/
private lemma commute (hx : x ∈ A n) (r : ℕ) :
    E ((F ^ (r + 1)) x) - (F ^ (r + 1)) (E x) =
      (((r : k) + 1) * (2 * (n : k) - r)) • (F ^ r) x := by
  induction r with
  | zero => simpa using g.comm n x hx
  | succ r ih =>
    rw [pow_succ' F (r + 1), Module.End.mul_apply, Module.End.mul_apply,
      ← sub_add_sub_cancel _ (F (E ((F ^ (r + 1)) x))), g.comm _ _ (lower_pow g hx (r + 1)),
      ← map_sub, ih, map_smul, ← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

include hc

/-- Modulo any stable subspace containing `E x`, the string from `x` ends by step `2n`.
For negative `n` this forces `x` itself into the subspace. -/
private lemma lower_mem (hE : T.map E ≤ T) (hF : T.map F ≤ T)
    (hx : x ∈ A n) (he : E x ∈ T) (r : ℕ) (hr : 2 * n < r) : (F ^ r) x ∈ T := by
  let b := max r (n + d + 1).toNat
  refine Nat.decreasingInduction' (P := fun j => (F ^ j) x ∈ T) ?_
    (show r ≤ b from le_max_left _ _) ?_
  · intro j hj hjr ih
    unfold b at hj
    have h₁ : (j : k) + 1 ≠ 0 := by
      simpa using small_cast hc (j + 1 : ℤ) (by omega) (by omega)
    have h₂ : 2 * (n : k) - (j : k) ≠ 0 := by
      rw [← neg_ne_zero, neg_sub]
      simpa using small_cast hc (j - 2 * n : ℤ) (by omega) (by omega)
    apply (T.smul_mem_iff (mul_ne_zero h₁ h₂)).mp
    rw [← commute g hx j]
    exact T.sub_mem (hE ⟨_, ih, rfl⟩) (stable_pow hF he _)
  · have h := lower_pow g hx b
    rw [g.bounded _ (by unfold b; omega), mem_bot] at h
    exact h.symm ▸ T.zero_mem

/-- The coefficient of the highest vector recovered from a string is a unit
throughout the indicated range. -/
private lemma recover (hx : x ∈ A n) (he : E x = 0) (hd : n ≤ d)
    (r : ℕ) (hr : (r : ℤ) ≤ 2 * n) :
    ∃ c : k, c ≠ 0 ∧ (E ^ r) ((F ^ r) x) = c • x := by
  induction r with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ r ih =>
    obtain ⟨c, hc', hc''⟩ := ih (by omega)
    have h₁ : (r : k) + 1 ≠ 0 := by
      simpa using small_cast hc (r + 1 : ℤ) (by omega) (by omega)
    have h₂ : 2 * (n : k) - (r : k) ≠ 0 := by
      simpa using small_cast hc (2 * n - r) (by omega) (by omega)
    refine ⟨_, mul_ne_zero (mul_ne_zero h₁ h₂) hc', ?_⟩
    have h := commute g hx r
    rw [he, map_zero, sub_zero] at h
    rw [pow_succ E, Module.End.mul_apply, h, map_smul, hc'', ← mul_smul]

/-- In nonnegative degree one can cancel the last nonzero iterate of `E` by
subtracting a term from a highest vector string. -/
private lemma mem_of_nonneg (hF : T.map F ≤ T)
    (htop : ∀ (m : ℤ), 0 ≤ m → ∀ y ∈ A m, E y = 0 → y ∈ T)
    (hn : 0 ≤ n) (hx : x ∈ A n) : x ∈ T := by
  suffices ∀ r : ℕ, ∀ y ∈ A n, (E ^ r) y = 0 → y ∈ T by
    apply this (d + 1) x hx
    have h := raise_pow g hx (d + 1)
    rwa [g.bounded _ (by omega), mem_bot] at h
  intro r
  induction r with
  | zero =>
    intro y _ he
    rw [pow_zero, Module.End.one_apply] at he
    exact he.symm ▸ T.zero_mem
  | succ r ih =>
    intro y hy he
    by_cases hz : (E ^ r) y = 0
    · exact ih y hy hz
    have h := raise_pow g hy r
    have hd : n + r ≤ (d : ℤ) := by
      by_contra! hnd
      rw [g.bounded _ (by omega), mem_bot] at h
      contradiction
    rw [pow_succ', Module.End.mul_apply] at he
    obtain ⟨c, hc', hc''⟩ := recover g hc h he hd r (by omega)
    have hm := stable_pow hF (htop _ (by omega) _ h he) r
    apply (T.smul_mem_iff hc').mp
    refine (T.sub_mem_iff_left hm).mp (ih _ ((A n).sub_mem ((A n).smul_mem c hy) ?_) ?_)
    · simpa using lower_pow g h r
    · rw [map_sub, map_smul, hc'', sub_self]

private lemma eq_top_of_highest (hE : T.map E ≤ T) (hF : T.map F ≤ T)
    (htop : ∀ (m : ℤ), 0 ≤ m → ∀ y ∈ A m, E y = 0 → y ∈ T) : T = ⊤ := by
  suffices ∀ i : ℕ, ∀ n : ℤ, -(i : ℤ) ≤ n → A n ≤ T by
    apply top_unique
    rw [← g.total]
    exact iSup_le fun n => this n.natAbs n (by omega)
  intro i
  induction i with
  | zero =>
    intro n hn x hx
    exact mem_of_nonneg g hc hF htop (by omega) hx
  | succ i ih =>
    intro n hn x hx
    by_cases h : 0 ≤ n
    · exact mem_of_nonneg g hc hF htop h hx
    have he : E x ∈ T := ih (n + 1) (by omega) (g.raise n x hx)
    simpa using lower_mem g hc hE hF hx he 0 (by omega)

private def segment (F : Module.End k V) (x : V) (r : ℕ) : Submodule k V :=
  span k {y | ∃ j : ℕ, j < r ∧ (F ^ j) x = y}

omit g hc in
private lemma mem_segment {i r : ℕ} (h : i < r) : (F ^ i) x ∈ segment F x r :=
  subset_span ⟨i, h, rfl⟩

/-- A subspace stable under `E` which misses the highest vector meets the string
trivially. A power of `E` singles out the last coefficient at each step. -/
private lemma disjoint_segment (hE : T.map E ≤ T) (hx : x ∈ A n) (he : E x = 0)
    (hd : n ≤ d) (ht : x ∉ T) (r : ℕ) (hr : (r : ℤ) ≤ 2 * n + 1) :
    Disjoint T (segment F x r) := by
  induction r with
  | zero => simp [segment]
  | succ r ih =>
    have hs : segment F x (r + 1) ≤ segment F x r ⊔ k ∙ (F ^ r) x := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff.mp hi |>.lt_or_eq with h | h
      · exact mem_sup_left (mem_segment h)
      · subst i
        exact mem_sup_right (mem_span_singleton_self _)
    have hk : segment F x r ≤ LinearMap.ker (E ^ r) := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨c, _, h⟩ := recover g hc hx he hd i (by omega)
      obtain ⟨j, hj⟩ : ∃ j : ℕ, r = j + (i + 1) := ⟨r - (i + 1), by omega⟩
      change (E ^ r) ((F ^ i) x) = 0
      rw [hj, pow_add, pow_succ' E i, Module.End.mul_apply,
        Module.End.mul_apply, h, map_smul, he, smul_zero, map_zero]
    rw [Submodule.disjoint_def]
    intro y hy hy'
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp (hs hy')
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hw
    obtain ⟨c, hc', hc''⟩ := recover g hc hx he hd r (by omega)
    have hm := stable_pow hE hy r
    rw [map_add, LinearMap.mem_ker.mp (hk hz), zero_add, map_smul, hc''] at hm
    have ha : a = 0 := by
      by_contra h
      exact ht ((T.smul_mem_iff hc').mp ((T.smul_mem_iff h).mp hm))
    rw [ha, zero_smul, add_zero] at hy ⊢
    exact Submodule.disjoint_def.mp (ih (by omega)) z hy hz

private lemma exists_string (hE : T.map E ≤ T) (hx : x ∈ A n) (he : E x = 0)
    (hn : 0 ≤ n) (ht : x ∉ T) :
    ∃ S : Submodule k V, x ∈ S ∧ Disjoint T S ∧ S.map E ≤ S ∧ S.map F ≤ S := by
  have hd : n ≤ d := by
    by_contra! h
    rw [g.bounded _ (by omega), mem_bot] at hx
    exact ht (hx.symm ▸ T.zero_mem)
  let r := (2 * n).toNat + 1
  have hr : (r : ℤ) = 2 * n + 1 := by unfold r; omega
  refine ⟨segment F x r, ?_, disjoint_segment g hc hE hx he hd ht r hr.le, ?_, ?_⟩
  · simpa using (mem_segment (F := F) (x := x) (show 0 < r by omega))
  · apply map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change E ((F ^ j) x) ∈ segment F x r
    cases j with
    | zero => simp [he]
    | succ j =>
      have h := commute g hx j
      rw [he, map_zero, sub_zero] at h
      rw [h]
      exact smul_mem _ _ (mem_segment (by omega))
  · apply map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change F ((F ^ j) x) ∈ segment F x r
    rw [← Module.End.mul_apply, ← pow_succ']
    by_cases h : j + 1 < r
    · exact mem_segment h
    have hz := lower_mem g hc (T := ⊥) (by simp) (by simp) hx (by simp [he]) (j + 1) (by omega)
    rw [mem_bot] at hz
    rw [hz]
    exact zero_mem _

omit g hc in
private lemma stable_sup {U : Submodule k V} (h : T.map E ≤ T) (h' : U.map E ≤ U) :
    (T ⊔ U).map E ≤ T ⊔ U := by
  rw [Submodule.map_sup]
  exact sup_le_sup h h'

omit g hc in
private lemma disjoint_extend {W U S : Submodule k V} (hu : Disjoint W U)
    (hs : Disjoint (W ⊔ U) S) : Disjoint W (U ⊔ S) := by
  rw [Submodule.disjoint_def] at *
  intro x hx hx'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
  have hz' : z ∈ W ⊔ U := by
    simpa using (W ⊔ U).sub_mem (mem_sup_left hx) (mem_sup_right hy)
  rw [hs z hz' hz, add_zero] at hx ⊢
  exact hu y hx hy

end GradedSl2Strings

open GradedSl2Strings

/-- Bounded graded sl₂ actions in the specified characteristic range admit
stable complements to all invariant subspaces. -/
theorem gradedSl2Semisimplicity : GradedSl2SemisimplicityStatement.{u, v} := by
  intro k _ V _ _ _ A E F d g hc W hWE hWF
  let p : Set (Submodule k V) := {U | Disjoint W U ∧ U.map E ≤ U ∧ U.map F ≤ U}
  have hp : p.Nonempty := ⟨⊥, by simp [p]⟩
  obtain ⟨U, ⟨hu, hUE, hUF⟩, hmax⟩ :=
    (IsNoetherian.wf (inferInstance : IsNoetherian k V)).exists_maximal p hp
  refine ⟨U, ⟨hu, ?_⟩, hUE, hUF⟩
  have hE := stable_sup hWE hUE
  have hF := stable_sup hWF hUF
  apply codisjoint_iff.mpr
  apply eq_top_of_highest g hc hE hF
  intro n hn x hx he
  by_contra ht
  obtain ⟨S, hxs, hs, hSE, hSF⟩ := exists_string g hc hE hx he hn ht
  have hu' : U ⊔ S ≤ U := hmax (y := U ⊔ S)
    ⟨disjoint_extend hu hs, stable_sup hUE hSE, stable_sup hUF hSF⟩ le_sup_left
  exact ht (Submodule.mem_sup_right (hu' (Submodule.mem_sup_right hxs)))

end Langlands.Algebra
