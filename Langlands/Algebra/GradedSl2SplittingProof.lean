import Langlands.Algebra.GradedSl2
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! # Splitting a bounded graded sl₂ action at nonnegative degrees -/

universe u v

namespace Langlands.Algebra

namespace IsGradedSl2

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {A : ℤ → Submodule k V} {E F : Module.End k V} {d : ℕ}
  {n : ℤ} {x : V}

/-- Interchanging the operators reverses the grading. -/
theorem reverse (h : IsGradedSl2 A E F d) : IsGradedSl2 (fun i ↦ A (-i)) F E d where
  total := by
    rw [← top_le_iff, ← h.total]
    exact iSup_le fun i ↦ le_iSup_of_le (-i) (by simp)
  independent := h.independent.comp neg_injective
  bounded i hi := h.bounded (-i) (by simpa)
  raise i y hy := by simpa [neg_add, sub_eq_add_neg, add_comm] using h.lower (-i) y hy
  lower i y hy := by simpa [neg_sub, sub_eq_add_neg, add_comm] using h.raise (-i) y hy
  comm i y hy := by
    rw [← neg_sub, h.comm (-i) y hy]
    simp

/-- The degree of a power of the raising operator applied to a homogeneous vector. -/
theorem pow_raise_mem (h : IsGradedSl2 A E F d) (hx : x ∈ A n) (r : ℕ) :
    (E ^ r) x ∈ A (n + r) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    simpa only [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← add_assoc] using
      h.raise _ _ ih

/-- Commuting the lowering operator through a positive power of the raising operator. -/
theorem pow_raise_lower (h : IsGradedSl2 A E F d) (hx : x ∈ A n) (r : ℕ) :
    (E ^ (r + 1)) (F x) = F ((E ^ (r + 1)) x) +
      (((r : k) + 1) * (2 * (n : k) + r)) • ((E ^ r) x) := by
  induction r with
  | zero => simpa using sub_eq_iff_eq_add'.mp (h.comm n x hx)
  | succ r ih =>
    have hc := sub_eq_iff_eq_add'.mp (h.comm _ _ (h.pow_raise_mem hx (r + 1)))
    rw [pow_succ' E (r + 1), Module.End.mul_apply, ih, map_add, map_smul, hc,
      Module.End.mul_apply, add_assoc, pow_succ' E r, Module.End.mul_apply, ← add_smul]
    push_cast
    congr 2
    ring

/-- The characteristic hypothesis makes every integer from one to `2 * d` a unit. -/
theorem cast_ne_zero (hc : ringChar k = 0 ∨ 2 * d < ringChar k)
    {j : ℕ} (hj : 0 < j) (hd : j ≤ 2 * d) : (j : k) ≠ 0 := by
  rw [Ne, ringChar.spec]
  rcases hc with h | h
  · rw [h, zero_dvd_iff]
    exact hj.ne'
  · exact Nat.not_dvd_of_pos_of_lt hj (hd.trans_lt h)

/-- The composite `E ∘ F` has trivial kernel on each positive degree. -/
theorem raise_lower_eq_zero (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) (hn : 0 < n) (hx : x ∈ A n)
    (hz : E (F x) = 0) : x = 0 := by
  by_contra hx0
  have hex : ∃ j : ℕ, (E ^ j) x = 0 := by
    refine ⟨d, ?_⟩
    have hm := h.pow_raise_mem hx d
    rwa [h.bounded _ (by omega), Submodule.mem_bot] at hm
  obtain ⟨r, hr, hr'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun j ↦ (E ^ j) x = 0) (by simpa) hex
  have hbound : n + r ≤ d := by
    by_contra hout
    have hm := h.pow_raise_mem hx r
    rw [h.bounded _ (by omega), Submodule.mem_bot] at hm
    exact hr hm
  have h₁ : (r : k) + 1 ≠ 0 := by
    simpa using cast_ne_zero hc (j := r + 1) (by omega) (by omega)
  have h₂ : 2 * (n : k) + r ≠ 0 := by
    have hcast : (n.toNat : k) = (n : k) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]
    simpa [Nat.cast_add, Nat.cast_mul, hcast] using
      cast_ne_zero hc (j := 2 * n.toNat + r) (by omega) (by omega)
  have heq := h.pow_raise_lower hx r
  rw [hr', map_zero, zero_add, pow_succ, Module.End.mul_apply, hz, map_zero] at heq
  exact (smul_ne_zero (mul_ne_zero h₁ h₂) hr) heq.symm

/-- Injectivity of the lowering operator on a positive degree. -/
theorem disjoint_ker_lower (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) (hn : 0 < n) :
    Disjoint (A n) (LinearMap.ker F) := by
  refine Submodule.disjoint_def.mpr fun y hy hyF ↦ h.raise_lower_eq_zero hc hn hy ?_
  rw [LinearMap.mem_ker.mp hyF, map_zero]

/-- Injectivity of the raising operator on a negative degree. -/
theorem disjoint_ker_raise (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) (hn : n < 0) :
    Disjoint (A n) (LinearMap.ker E) := by
  simpa using h.reverse.disjoint_ker_lower hc (neg_pos.mpr hn)

/-- The highest vectors are the sum of their homogeneous pieces of nonnegative degree. -/
theorem ker_raise_eq_iSup (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) :
    LinearMap.ker E = ⨆ i : ℕ, A i ⊓ LinearMap.ker E := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_right)
  intro y hy
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp A y).mp
    (by rw [h.total]; exact Submodule.mem_top)
  have hind : iSupIndep (fun i ↦ A (i + 1)) :=
    h.independent.comp (f := fun i ↦ i + 1) (fun _ _ he ↦ add_right_cancel he)
  change E (∑ i ∈ f.support, f i) = 0 at hy
  rw [map_sum] at hy
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind f.support
    (fun i ↦ E (f i)) (fun i _ ↦ h.raise i _ (hf i)) hy
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hfi : f i ∈ LinearMap.ker E := hzero i hi
  rcases lt_or_ge i 0 with hneg | hnonneg
  · rw [Submodule.disjoint_def.mp (h.disjoint_ker_raise hc hneg) _ (hf i) hfi]
    exact Submodule.zero_mem _
  · exact Submodule.mem_iSup_of_mem i.toNat
      (Submodule.mem_inf.mpr ⟨by simpa only [Int.toNat_of_nonneg hnonneg] using hf i, hfi⟩)

variable [FiniteDimensional k V]

/-- The composite `E ∘ F` maps each positive degree onto itself. -/
theorem exists_raise_lower_eq (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) (hn : 0 < n) (hx : x ∈ A n) :
    ∃ y ∈ A n, E (F y) = x := by
  have hstable : ∀ y ∈ A n, (E.comp F) y ∈ A n := by
    intro y hy
    simpa using h.raise _ _ (h.lower n y hy)
  have hinj : Function.Injective ((E.comp F).restrict hstable) := by
    rw [LinearMap.injective_restrict_iff, Submodule.disjoint_def]
    exact fun y hy hyEF ↦ h.raise_lower_eq_zero hc hn hy hyEF
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj ⟨x, hx⟩
  exact ⟨y, y.property, congrArg Subtype.val hy⟩

/-- The raising operator is onto the next degree from each nonnegative degree. -/
theorem map_raise_eq (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) (hn : 0 ≤ n) :
    (A n).map E = A (n + 1) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun y hy ↦ h.raise n y hy) ?_
  intro y hy
  obtain ⟨z, hz, heq⟩ := h.exists_raise_lower_eq hc (by omega : 0 < n + 1) hy
  exact ⟨F z, by simpa using h.lower _ _ hz, heq⟩

/-- In a nonnegative degree the image from above complements the highest vectors. -/
theorem splitting (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) (hn : 0 ≤ n) :
    (A (n + 1)).map F ⊔ (A n ⊓ LinearMap.ker E) = A n ∧
    Disjoint ((A (n + 1)).map F) (LinearMap.ker E) := by
  have hl : (A (n + 1)).map F ≤ A n := by
    apply Submodule.map_le_iff_le_comap.mpr
    intro y hy
    exact Submodule.mem_comap.mpr (by simpa using h.lower _ _ hy)
  have hp : 0 < n + 1 := by omega
  refine ⟨le_antisymm (sup_le hl inf_le_left) ?_, Submodule.disjoint_def.mpr ?_⟩
  · intro y hy
    obtain ⟨z, hz, heq⟩ := h.exists_raise_lower_eq hc hp (h.raise _ _ hy)
    have hf : F z ∈ (A (n + 1)).map F := Submodule.mem_map_of_mem hz
    refine Submodule.mem_sup.mpr ⟨F z, hf, y - F z,
      Submodule.mem_inf.mpr ⟨(A n).sub_mem hy (hl hf), ?_⟩, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, heq, sub_self]
  · rintro _ ⟨y, hy, rfl⟩ hyE
    rw [h.raise_lower_eq_zero hc hp hy hyE, map_zero]

/-- Rank-nullity on the nonnegative degrees counts the highest vectors. -/
theorem finrank_ker_raise (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k) :
    Module.finrank k (LinearMap.ker E) = Module.finrank k (A 0) := by
  let B := ⨆ i : ℕ, A i
  let P := ⨆ i : ℕ, A ((i : ℤ) + 1)
  have hsum : A 0 ⊔ P = B := by
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
      (sup_iSup_nat_succ fun i : ℕ ↦ A i)
  have hdisj : Disjoint (A 0) P := by
    refine (h.independent 0).mono_right (iSup_le fun i ↦ ?_)
    refine le_iSup_of_le ((i : ℤ) + 1) ?_
    exact le_iSup (fun _ : (i : ℤ) + 1 ≠ 0 ↦ A (i + 1)) (by omega)
  have hmap : B.map E = P := by
    unfold B P
    rw [Submodule.map_iSup]
    exact iSup_congr fun i ↦ h.map_raise_eq hc (by omega)
  have hker : LinearMap.ker E ≤ B := by
    rw [h.ker_raise_eq_iSup hc]
    exact iSup_mono fun _ ↦ inf_le_left
  have hdim := (E.domRestrict B).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, hmap, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hker).finrank_eq] at hdim
  have hadd := (A 0).finrank_sup_add_finrank_inf_eq P
  rw [hsum, hdisj.eq_bot, finrank_bot, add_zero, add_comm (Module.finrank k (A 0))] at hadd
  exact Nat.add_left_cancel (hdim.trans hadd)

end IsGradedSl2

/-- The graded splitting and the dimension of the highest vector space. -/
theorem gradedSl2Splitting : GradedSl2SplittingStatement.{u, v} := by
  intro k _ V _ _ _ A E F d h hc
  exact ⟨fun _ ↦ h.disjoint_ker_lower hc, fun _ ↦ h.disjoint_ker_raise hc,
    fun _ ↦ h.splitting hc, h.ker_raise_eq_iSup hc, h.finrank_ker_raise hc⟩

end Langlands.Algebra
