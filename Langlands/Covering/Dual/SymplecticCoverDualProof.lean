import Langlands.Covering.Dual.CoverDualInstances
import Langlands.Covering.Dual.ModifiedRootDatumScaleProof
import Langlands.Covering.Dual.ModifiedRootDatumPolarProof

/-! # Proof of `SymplecticCoverDualStatement` -/

noncomputable section

universe u

open Module Submodule
open Langlands.Covering.BrylinskiDeligne

namespace Langlands.Covering.Dual

namespace SymplecticCover

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable (P : RootDatum ι X Y) (b : P.Base) {r : ℕ} (e : b.support ≃ Fin (r + 1))

/-- The entries of the Cartan matrix of type `C_{r+1}`. -/
theorem cartanC_apply (k l : Fin (r + 1)) :
    CartanMatrix.C (r + 1) k l =
      if k.val = l.val then 2 else if k.val + 1 = l.val then -1
      else if l.val + 1 = k.val then (if k.val = r then -2 else -1) else 0 := by
  simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff, Nat.add_sub_cancel]

/-- The simple coroot numbered `k`. -/
def sc (k : Fin (r + 1)) : Y := P.coroot (e.symm k)

/-- The simple root numbered `k`. -/
def sr (k : Fin (r + 1)) : X := P.root (e.symm k)

/-- The sum `α_m∨ + α_{m+1}∨ + ⋯ + α_r∨` of the simple coroots numbered at least `m`. -/
def tail (m : ℕ) : Y := ∑ a : Fin (r + 1), if m ≤ a.val then sc P b e a else 0

/-- The vector `f_k = α_k∨ + ⋯ + α_r∨` for `k ∈ Fin (r + 1)`. -/
abbrev ftail (k : Fin (r + 1)) : Y := tail P b e k.val

variable {P b e}

theorem tail_eq_add (m : ℕ) (hm : m ≤ r) :
    tail P b e m = sc P b e ⟨m, Nat.lt_succ_of_le hm⟩ + tail P b e (m + 1) := by
  rw [← sub_eq_iff_eq_add]
  unfold tail
  rw [← Finset.sum_sub_distrib]
  have h : ∀ a : Fin (r + 1),
      ((if m ≤ a.val then sc P b e a else 0) - if m + 1 ≤ a.val then sc P b e a else 0) =
        if (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (r + 1)) = a then sc P b e a else 0 := by
    intro a
    by_cases h1 : m + 1 ≤ a.val
    · have h2 : m ≤ a.val := by omega
      have h3 : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (r + 1)) ≠ a := by
        intro h
        rw [← h] at h1
        simp at h1
      simp [h1, h2, h3]
    · by_cases h2 : m ≤ a.val
      · have h3 : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (r + 1)) = a :=
          Fin.ext (by show m = a.val; omega)
        simp [h1, h2, h3]
      · have h3 : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (r + 1)) ≠ a := by
          intro h
          rw [← h] at h2
          simp at h2
        simp [h1, h2, h3]
  simp_rw [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem tail_eq_zero (m : ℕ) (hm : r < m) : tail P b e m = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  have : ¬ m ≤ a.val := by have := a.isLt; omega
  simp [this]

theorem tail_last : tail P b e r = sc P b e (Fin.last r) := by
  rw [tail_eq_add r le_rfl, tail_eq_zero (r + 1) (Nat.lt_succ_self r), add_zero]
  rfl

variable (hC : ∀ i j : b.support, P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j))
include hC

theorem sr_sc (k l : Fin (r + 1)) :
    P.toLinearMap (sr P b e k) (sc P b e l) = CartanMatrix.C (r + 1) k l := by
  have h := hC (e.symm k) (e.symm l)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h

theorem sr_tail_eq_zero (k : Fin (r + 1)) (m : ℕ) (hm : k.val + 2 ≤ m) :
    P.toLinearMap (sr P b e k) (tail P b e m) = 0 := by
  rw [tail, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  split_ifs with h
  · rw [sr_sc hC, cartanC_apply]
    split_ifs <;> first | rfl | omega
  · exact map_zero _

theorem sr_tail_succ (m : ℕ) (hm : m < r) :
    P.toLinearMap (sr P b e ⟨m, by omega⟩) (tail P b e (m + 1)) = -1 := by
  rw [tail_eq_add (m + 1) hm, map_add,
    sr_tail_eq_zero hC ⟨m, by omega⟩ (m + 1 + 1) (by show m + 2 ≤ m + 1 + 1; omega), add_zero,
    sr_sc hC, cartanC_apply]
  simp

variable (Q : QuadraticForm ℤ Y) (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)

omit hC in
theorem polarBilin_comm (y z : Y) : Q.polarBilin y z = Q.polarBilin z y := by
  simp only [QuadraticMap.polarBilin_apply_apply]
  exact QuadraticMap.polar_comm Q y z

include hQ

omit hC in
theorem polarBilin_sc (k : Fin (r + 1)) (y : Y) :
    Q.polarBilin (sc P b e k) y = Q (sc P b e k) * P.toLinearMap (sr P b e k) y :=
  polarBilin_coroot P Q _ (hQ _) y

variable (hlast : Q (P.coroot (e.symm (Fin.last r))) = 1)
include hlast

/-- The value of `Q` at the coroots of the short simple roots is `2`. -/
theorem Q_sc_of_lt (k : Fin (r + 1)) (hk : k.val < r) : Q (sc P b e k) = 2 := by
  suffices h : ∀ j : ℕ, ∀ k : Fin (r + 1), k.val + 1 + j = r → Q (sc P b e k) = 2 from
    h (r - k.val - 1) k (by omega)
  intro j
  induction j with
  | zero =>
    intro k hk
    have hsym := polarBilin_comm Q (sc P b e k) (sc P b e (Fin.last r))
    rw [polarBilin_sc Q hQ, polarBilin_sc Q hQ, sr_sc hC, sr_sc hC, cartanC_apply,
      cartanC_apply, show Q (sc P b e (Fin.last r)) = 1 from hlast] at hsym
    simp only [Fin.val_last] at hsym
    split_ifs at hsym <;> omega
  | succ j ih =>
    intro k hk
    have hk1 : k.val + 1 < r + 1 := by omega
    have hl := ih ⟨k.val + 1, hk1⟩ (by show k.val + 1 + 1 + j = r; omega)
    have hsym := polarBilin_comm Q (sc P b e k) (sc P b e ⟨k.val + 1, hk1⟩)
    rw [polarBilin_sc Q hQ, polarBilin_sc Q hQ, sr_sc hC, sr_sc hC, cartanC_apply,
      cartanC_apply, hl] at hsym
    dsimp only at hsym
    split_ifs at hsym <;> omega

theorem Q_sc (k : Fin (r + 1)) : Q (sc P b e k) = 1 ∨ Q (sc P b e k) = 2 := by
  by_cases hk : k.val < r
  · exact Or.inr (Q_sc_of_lt hC Q hQ hlast k hk)
  · left
    have : k = Fin.last r := Fin.ext (by show k.val = r; omega)
    rw [this]
    exact hlast

/-- `Q` takes only the values `1` and `2` at coroots. -/
theorem Q_coroot [Finite ι] [P.IsReduced] (i : ι) :
    Q (P.coroot i) = 1 ∨ Q (P.coroot i) = 2 := by
  refine b.induction_reflect (p := fun i => Q (P.coroot i) = 1 ∨ Q (P.coroot i) = 2) i ?_ ?_ ?_
  · intro j hj
    rwa [RootPairing.coroot_reflectionPerm, hQ]
  · intro j hj
    have h := Q_sc hC Q hQ hlast (e ⟨j, hj⟩)
    rwa [sc, Equiv.symm_apply_apply] at h
  · intro j k hj _
    rwa [RootPairing.coroot_reflectionPerm, hQ]

/-- The vectors `f_m = α_m∨ + ⋯ + α_r∨` all take the value `1` under `Q`. -/
theorem Q_tail (m : ℕ) (hm : m ≤ r) : Q (tail P b e m) = 1 := by
  suffices h : ∀ j : ℕ, ∀ m : ℕ, m + j = r → Q (tail P b e m) = 1 from h (r - m) m (by omega)
  intro j
  induction j with
  | zero =>
    intro m hm
    have : m = r := by omega
    rw [this, tail_last]
    exact hlast
  | succ j ih =>
    intro m hm
    have h1 := ih (m + 1) (by omega)
    have hm' : m < r + 1 := by omega
    have hrefl : P.coreflection (e.symm ⟨m, hm'⟩) (tail P b e (m + 1)) = tail P b e m := by
      rw [RootPairing.coreflection_apply, tail_eq_add m (by omega),
        show P.root' (e.symm ⟨m, hm'⟩) (tail P b e (m + 1)) = -1 from
          sr_tail_succ hC m (by omega),
        neg_one_smul, sub_neg_eq_add]
      exact add_comm _ _
    rw [← hrefl, hQ, h1]

theorem polarBilin_tail_self (m : ℕ) (hm : m ≤ r) :
    Q.polarBilin (tail P b e m) (tail P b e m) = 2 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, Q_tail hC Q hQ hlast m hm]
  norm_num

theorem polarBilin_tail_of_lt (m l : ℕ) (hml : m < l) (hl : l ≤ r) :
    Q.polarBilin (tail P b e m) (tail P b e l) = 0 := by
  suffices h : ∀ j : ℕ, ∀ m : ℕ, m + 1 + j = l → Q.polarBilin (tail P b e m) (tail P b e l) = 0
    from h (l - m - 1) m (by omega)
  intro j
  induction j with
  | zero =>
    intro m hm
    obtain rfl : l = m + 1 := by omega
    have hm' : m < r := by omega
    rw [tail_eq_add m (by omega), map_add, LinearMap.add_apply, polarBilin_sc Q hQ,
      Q_sc_of_lt hC Q hQ hlast ⟨m, by omega⟩ hm', sr_tail_succ hC m hm',
      polarBilin_tail_self hC Q hQ hlast (m + 1) hl]
    norm_num
  | succ j ih =>
    intro m hm
    rw [tail_eq_add m (by omega), map_add, LinearMap.add_apply, polarBilin_sc Q hQ,
      sr_tail_eq_zero hC ⟨m, by omega⟩ l (by show m + 2 ≤ l; omega), mul_zero, zero_add]
    exact ih (m + 1) (by omega)

/-- `B_Q(f_k, f_l) = 2 δ_{kl}`. -/
theorem polarBilin_ftail (k l : Fin (r + 1)) :
    Q.polarBilin (ftail P b e k) (ftail P b e l) = if k = l then 2 else 0 := by
  have hk := k.isLt
  have hl := l.isLt
  split_ifs with h
  · subst h
    exact polarBilin_tail_self hC Q hQ hlast _ (by omega)
  · have h' : k.val ≠ l.val := fun h' => h (Fin.ext h')
    rcases Nat.lt_or_gt_of_ne h' with h'' | h''
    · exact polarBilin_tail_of_lt hC Q hQ hlast _ _ h'' (by omega)
    · rw [polarBilin_comm]
      exact polarBilin_tail_of_lt hC Q hQ hlast _ _ h'' (by omega)

omit hC hQ hlast in
/-- If the coroots span `Y`, so do the vectors `f_k`. -/
theorem span_ftail (hspan : P.corootSpan ℤ = ⊤) :
    span ℤ (Set.range (ftail P b e)) = ⊤ := by
  rw [eq_top_iff, ← hspan, RootPairing.corootSpan, ← b.span_int_coroot_support, span_le]
  rintro _ ⟨i, hi, rfl⟩
  have hmem : ∀ m : ℕ, tail P b e m ∈ span ℤ (Set.range (ftail P b e)) := by
    intro m
    by_cases hm : m ≤ r
    · exact subset_span ⟨⟨m, by omega⟩, rfl⟩
    · rw [tail_eq_zero m (by omega)]
      exact zero_mem _
  have hk := (e ⟨i, hi⟩).isLt
  have hsc : P.coroot i = tail P b e (e ⟨i, hi⟩).val - tail P b e ((e ⟨i, hi⟩).val + 1) := by
    rw [tail_eq_add (e ⟨i, hi⟩).val (by omega), add_sub_cancel_right]
    simp [sc]
  rw [SetLike.mem_coe, hsc]
  exact sub_mem (hmem _) (hmem _)

/-- Coordinates in the basis `f`: `y = ∑ c_k f_k` with `B_Q(y, f_k) = 2 c_k`. -/
theorem exists_coord (hspan : P.corootSpan ℤ = ⊤) (y : Y) :
    ∃ c : Fin (r + 1) → ℤ, ∑ k, c k • ftail P b e k = y ∧
      ∀ k, Q.polarBilin y (ftail P b e k) = 2 * c k := by
  have hy : y ∈ span ℤ (Set.range (ftail P b e)) := by
    rw [span_ftail hspan]
    exact mem_top
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).mp hy
  refine ⟨c, hc, fun k => ?_⟩
  rw [← hc, map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, polarBilin_ftail hC Q hQ hlast, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end SymplecticCover

open SymplecticCover in
/-- The hypotheses of `ModifiedRootDatumScaleStatement` and `ModifiedRootDatumPolarStatement`
hold for type `C` covers with `Q = 1` at the coroot of the long simple root, for odd and even
degrees respectively; hence these two criteria give `SymplecticCoverDualStatement`. -/
theorem symplecticCoverDual_of_criteria (hS : ModifiedRootDatumScaleStatement.{u})
    (hP : ModifiedRootDatumPolarStatement.{u}) : SymplecticCoverDualStatement.{u} := by
  intro ι X Y _ _ _ _ P _ b r e hspan hC Q hQ hlast n hn
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · obtain ⟨m, hm⟩ := hodd
    have hmZ : (n : ℤ) = 2 * m + 1 := by omega
    have hlat : ∀ y ∈ congruenceLattice Q.polarBilin n, ∃ z : Y, y = (n : ℤ) • z := by
      intro y hy
      obtain ⟨c, hc, hB⟩ := exists_coord hC Q hQ hlast hspan y
      have hdvd : ∀ k, (n : ℤ) ∣ c k := by
        intro k
        obtain ⟨t, ht⟩ := (mem_congruenceLattice Q.polarBilin n).mp hy (ftail P b e k)
        rw [hB k] at ht
        exact ⟨t * (m + 1) - c k, by linear_combination (↑m + 1) * ht + c k * hmZ⟩
      choose d hd using hdvd
      refine ⟨∑ k, d k • ftail P b e k, ?_⟩
      rw [← hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hd k, mul_smul]
    have hgcd : ∀ i : ι, Int.gcd n (Q (P.coroot i)) = 1 := by
      intro i
      rcases Q_coroot hC Q hQ hlast i with h | h <;> rw [h]
      · exact Int.gcd_one_right _
      · rw [← Int.isCoprime_iff_gcd_eq_one, hmZ]
        exact ⟨1, -(m : ℤ), by ring⟩
    obtain ⟨f, hf, -⟩ := hS ι X Y P Q n hn hQ hlat hgcd
    exact ⟨f, hf⟩
  · obtain ⟨m, hm⟩ := heven
    have hmZ : (n : ℤ) = 2 * m := by omega
    have huniq : ∀ x : X, ∃! y : Y, ∀ z : Y, Q.polarBilin y z = (n : ℤ) * P.toLinearMap x z := by
      intro x
      set y : Y := ∑ k, ((m : ℤ) * P.toLinearMap x (ftail P b e k)) • ftail P b e k with hy
      have hyB : ∀ z : Y, Q.polarBilin y z = (n : ℤ) * P.toLinearMap x z := by
        have hlin : Q.polarBilin y = (n : ℤ) • P.toLinearMap x :=
          LinearMap.ext_on_range (span_ftail (b := b) (e := e) hspan) fun k => by
            rw [LinearMap.smul_apply, smul_eq_mul, hy, map_sum, LinearMap.sum_apply]
            simp_rw [map_smul, LinearMap.smul_apply, polarBilin_ftail hC Q hQ hlast, smul_eq_mul,
              mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hmZ]
            ring
        intro z
        rw [hlin, LinearMap.smul_apply, smul_eq_mul]
      refine ⟨y, hyB, fun y' hy' => ?_⟩
      obtain ⟨c, hc, hB⟩ := exists_coord hC Q hQ hlast hspan y'
      obtain ⟨c', hc', hB'⟩ := exists_coord hC Q hQ hlast hspan y
      have hcc : c = c' := by
        funext k
        have h1 := hB k
        have h2 := hB' k
        rw [hy', ← hyB] at h1
        linarith
      rw [← hc, ← hc', hcc]
    have hdvd : ∀ i : ι, 0 < Q (P.coroot i) ∧ Q (P.coroot i) ∣ (n : ℤ) := by
      intro i
      rcases Q_coroot hC Q hQ hlast i with h | h <;> rw [h]
      · exact ⟨one_pos, one_dvd _⟩
      · exact ⟨two_pos, ⟨m, hmZ⟩⟩
    obtain ⟨f, hf, -⟩ := hP ι X Y P Q n hn hQ huniq hdvd
    exact ⟨f, hf⟩

/-- For a simply connected type `C_{r+1}` root datum and a Weyl-invariant quadratic form with
`Q = 1` at the coroot of the long simple root, the modified root datum is equivalent to `P` when
the degree is odd and to the dual datum `P.flip` when the degree is even, in both cases by an
equivalence that is the identity on indices. -/
theorem symplecticCoverDual : SymplecticCoverDualStatement.{u} :=
  symplecticCoverDual_of_criteria modifiedRootDatumScale modifiedRootDatumPolar

end Langlands.Covering.Dual
