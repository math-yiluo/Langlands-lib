import Langlands.Algebra.WeightKillingRadical
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.Killing
import Mathlib.Data.Fintype.Pigeonhole

/-! # The Killing form on fixed points of a Lie automorphism permuting root lines -/

noncomputable section

namespace Langlands.GroupScheme.FixedLieKilling

open LieAlgebra

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- The normalizer of an ad-nilpotent Lie subalgebra is Killing-orthogonal to it. -/
theorem killing_eq_zero_of_normalizes (I : LieSubalgebra k L)
    (hnil : ∀ z ∈ I, IsNilpotent (ad k L z)) {x y : L} (hx : x ∈ I)
    (hy : ∀ z ∈ I, ⁅y, z⁆ ∈ I) : killingForm k L x y = 0 := by
  have hI : LieModule.IsNilpotent I L :=
    (LieModule.isNilpotent_iff_forall' (R := k)).mpr fun z => hnil z z.2
  obtain ⟨m, hm⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top k).mp hI
  let F := fun n => (⊥ : LieSubmodule k I L).ucs n
  have stable (n : ℕ) (v : L) (hv : v ∈ F n) : ⁅y, v⁆ ∈ F n := by
    induction n generalizing v with
    | zero =>
      change v ∈ (⊥ : LieSubmodule k I L) at hv
      rw [LieSubmodule.mem_bot] at hv
      rw [hv, lie_zero]
      exact (F 0).zero_mem
    | succ n ih =>
      simp only [F, LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at hv ⊢
      intro z
      change ⁅(z : L), ⁅y, v⁆⁆ ∈ F n
      rw [leibniz_lie, ← lie_skew (z : L) y, neg_lie]
      exact (F n).add_mem ((F n).neg_mem (hv ⟨_, hy z z.2⟩)) (ih _ (hv z))
  have vanishes (n : ℕ) (v : L) (hv : v ∈ F n) :
      ((ad k L x * ad k L y) ^ n) v = 0 := by
    induction n generalizing v with
    | zero =>
      rw [pow_zero, Module.End.one_apply]
      exact (LieSubmodule.mem_bot v).mp hv
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply]
      apply ih
      have h := stable (n + 1) v hv
      rw [show F (n + 1) = (F n).normalizer from LieSubmodule.ucs_succ _ _,
        LieSubmodule.mem_normalizer] at h
      exact h ⟨x, hx⟩
  have hn : IsNilpotent (ad k L x * ad k L y) := by
    refine ⟨m, LinearMap.ext fun v => vanishes m v ?_⟩
    change v ∈ (⊥ : LieSubmodule k I L).ucs m
    rw [hm]
    exact LieSubmodule.mem_top v
  exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hn)

variable [CharZero k]

omit [FiniteDimensional k L] in
/-- If an invariant functional vanishes on fixed vectors, it vanishes on every line in
an invariant finite family. A nonzero value would normalize the iterates on each line. -/
theorem eq_zero_of_finite_lines {J : Type*} [Finite J] (V : J → Submodule k L)
    (hrank : ∀ j, Module.finrank k (V j) = 1) (e : L ≃ₗ⁅k⁆ L)
    (hperm : ∀ j, ∀ z ∈ V j, ∃ i, e z ∈ V i) (f : L →ₗ[k] k)
    (hf : ∀ z, f (e z) = f z) (hfix : ∀ z, e z = z → f z = 0)
    {j : J} {y : L} (hy : y ∈ V j) : f y = 0 := by
  classical
  by_contra hne
  let z := fun (n : ℕ) => e^[n] y
  have step (n : ℕ) : z (n+1) = e (z n) := Function.iterate_succ_apply' e n y
  have hz (n : ℕ) : f (z n) = f y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, hf, ih]
  have on_line (n : ℕ) : ∃ i, z n ∈ V i := by
    induction n with
    | zero => exact ⟨j, hy⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      rw [step]
      exact hperm i _ hi
  choose i hi using on_line
  have repeat_eq (a b : ℕ) (hab : i a = i b) : z a = z b := by
    have ha : (⟨z a, hi a⟩ : V (i a)) ≠ 0 := by
      intro h
      have h0 : z a = 0 := congrArg Subtype.val h
      apply hne
      rw [← hz a, h0, map_zero]
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (hrank (i a)) ha
      ⟨z b, hab.symm ▸ hi b⟩
    have hcz : c • z a = z b := congrArg Subtype.val hc
    have heq := congrArg f hcz
    rw [map_smul, hz, hz, smul_eq_mul] at heq
    have hc1 := mul_right_cancel₀ hne (heq.trans (one_mul _).symm)
    rwa [hc1, one_smul] at hcz
  obtain ⟨a, b, hab, hiab⟩ := Finite.exists_ne_map_eq_of_infinite i
  have per : ∃ a n : ℕ, 0 < n ∧ z (a + n) = z a := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b - a, Nat.sub_pos_of_lt h, by rw [Nat.add_sub_of_le h.le, repeat_eq a b hiab]⟩
    · exact ⟨b, a - b, Nat.sub_pos_of_lt h, by rw [Nat.add_sub_of_le h.le, repeat_eq a b hiab]⟩
  obtain ⟨a, n, hn, hperiod⟩ := per
  have fixed : e (∑ m ∈ Finset.range n, z (a + m)) = ∑ m ∈ Finset.range n, z (a + m) := by
    rw [map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← step, Nat.add_assoc]
    rw [Finset.sum_range_sub (fun m => z (a + m)), hperiod, Nat.add_zero, sub_self]
  have h := hfix _ fixed
  simp only [map_sum, hz, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hne) h

/-- Suppose a Lie automorphism preserves the collection of one-dimensional nonzero
weight spaces. If opposite spaces pair nontrivially, every fixed vector orthogonal
to the fixed algebra has weight zero. -/
theorem mem_zero_of_orthogonal {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ] {V : Λ → Submodule k L}
    (hV : DirectSum.IsInternal V)
    (hlie : ∀ {a b : Λ} {x y : L}, x ∈ V a → y ∈ V b → ⁅x, y⁆ ∈ V (a + b))
    (R : Set Λ) (hfin : R.Finite) (hR : ∀ a, a ≠ 0 → V a ≠ ⊥ → a ∈ R)
    (hrank : ∀ a ∈ R, Module.finrank k (V a) = 1)
    (hpair : ∀ a ∈ R, -a ∈ R ∧ ∃ u ∈ V a, ∃ v ∈ V (-a), killingForm k L u v ≠ 0)
    (e : L ≃ₗ⁅k⁆ L) (hperm : ∀ a ∈ R, ∀ z ∈ V a, ∃ b ∈ R, e z ∈ V b)
    {x : L} (hx : e x = x) (horth : ∀ y, e y = y → killingForm k L x y = 0) : x ∈ V 0 := by
  classical
  let := hfin.fintype
  have hor (a : Λ) (ha : a ∈ R) (v : L) (hv : v ∈ V a) : killingForm k L x v = 0 := by
    refine eq_zero_of_finite_lines (fun j : R => V j) (fun j => hrank j j.2) e ?_
      (killingForm k L x) ?_ horth (j := ⟨a, ha⟩) hv
    · intro j z hz
      obtain ⟨b, hb, he⟩ := hperm j j.2 _ hz
      exact ⟨⟨b, hb⟩, he⟩
    · intro z
      simpa only [hx] using killingForm_of_equiv_apply e x z
  have htop : x ∈ iSup V := by rw [hV.submodule_iSup_eq_top]; exact Submodule.mem_top
  obtain ⟨g, hg, hgx⟩ := (Submodule.mem_iSup_iff_exists_finsupp V x).mp htop
  rw [← hgx]
  apply Submodule.finsuppSum_mem
  intro a ha
  by_cases ha0 : a = 0
  · exact ha0 ▸ hg a
  have hroot : a ∈ R := hR _ ha0 fun h => ha (by
    simpa only [h, Submodule.mem_bot] using hg a)
  obtain ⟨hneg, u, hu, v, hv, huv⟩ := hpair a hroot
  have hsum := hor _ hneg v hv
  rw [← hgx, Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single_of_mem a (Finsupp.mem_support_iff.mpr ha)] at hsum
  · have hne : (⟨u, hu⟩ : V a) ≠ 0 := by
      intro h
      have : u = 0 := congrArg Subtype.val h
      exact huv (by rw [this, map_zero, LinearMap.zero_apply])
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (hrank a hroot) hne ⟨g a, hg a⟩
    have heq : c • u = g a := congrArg Subtype.val hc
    rw [← heq, map_smul, LinearMap.smul_apply, smul_eq_mul] at hsum
    rw [← heq, (mul_eq_zero.mp hsum).resolve_right huv, zero_smul]
    exact (V 0).zero_mem
  · intro b _ hb
    exact Langlands.Algebra.WeightKilling.killingForm_eq_zero_of_add_ne_zero hV hlie (hg b) hv
      (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hb)

end Langlands.GroupScheme.FixedLieKilling
