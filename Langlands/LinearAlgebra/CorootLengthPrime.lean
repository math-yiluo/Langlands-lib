import Langlands.LinearAlgebra.RootDatumFaceHeight
import Langlands.Ngo.GoodCharacteristic
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # Primes not dividing the square length of a coroot

For a finite root datum, the canonical coroot form takes on a coroot `α^∨` the value
`(α^∨, α^∨) = ∑_β ⟨β, α^∨⟩²`, the sum running over all roots `β`. For a reduced root datum and
a prime `p` with `3 (h_c - 1) < p` for the Coxeter bound `h_c` of every base `c` of the dual
root datum, this value is prime to `p` (`not_dvd_corootForm_coroot`).

When `|⟨β, α^∨⟩| ≤ 1` for all roots `β ≠ ±α`, take a base for which `α^∨` is dominant; then
`(α^∨, α^∨) = 4 (1 + ht(α^∨))`, with the height of `α^∨` taken in the dual base
(`corootForm_coroot_eq_of_long`), and `1 + ht(α^∨)` is at most the Coxeter bound of the dual
base. Otherwise some root `β ≠ ±α` has `⟨β, α^∨⟩ = ±m` with `m ∈ {2, 3}` and
`⟨α, β^∨⟩ = ±1`, so that `(α^∨, α^∨) = m (β^∨, β^∨)`, and one argues by induction on the
square length.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open RootPairing

namespace Langlands.LinearAlgebra.CorootLengthPrime

variable {J M N : Type*} [Fintype J] [AddCommGroup M] [AddCommGroup N] {P : RootDatum J M N}

/-- The square length of a coroot is the sum of the squared pairings of the roots with it. -/
theorem corootForm_coroot_self (i : J) :
    P.CorootForm (P.coroot i) (P.coroot i) = ∑ k, P.pairing k i * P.pairing k i := by
  simp only [corootForm_apply_apply, root'_coroot_eq_pairing]

theorem corootForm_comm (x y : N) : P.CorootForm x y = P.CorootForm y x := by
  simp only [corootForm_apply_apply, mul_comm]

/-- The square length of a coroot is at least `4`. -/
theorem four_le_corootForm_coroot (i : J) : 4 ≤ P.CorootForm (P.coroot i) (P.coroot i) := by
  rw [corootForm_coroot_self]
  have h : P.pairing i i * P.pairing i i ≤ ∑ k, P.pairing k i * P.pairing k i :=
    Finset.single_le_sum (f := fun k => P.pairing k i * P.pairing k i)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [pairing_same] at h
  linarith

/-- Invariance of the coroot form: `(α_i^∨, α_i^∨) ⟨α_i, α_k^∨⟩ = 2 (α_i^∨, α_k^∨)`. -/
theorem corootForm_mul_pairing (i k : J) :
    P.CorootForm (P.coroot i) (P.coroot i) * P.pairing i k =
      2 * P.CorootForm (P.coroot i) (P.coroot k) := by
  have h := congrArg (fun m => P.toLinearMap m (P.coroot k)) (P.corootForm_self_smul_root i)
  simp only [map_zsmul, map_nsmul, LinearMap.smul_apply, root_coroot_eq_pairing,
    toLinearMap_apply_CoPolarization, smul_eq_mul, nsmul_eq_mul] at h
  rw [h]
  push_cast
  ring

/-- `(α_i^∨, α_i^∨) ⟨α_i, α_k^∨⟩ = (α_k^∨, α_k^∨) ⟨α_k, α_i^∨⟩`. -/
theorem corootForm_mul_pairing_comm (i k : J) :
    P.CorootForm (P.coroot i) (P.coroot i) * P.pairing i k =
      P.CorootForm (P.coroot k) (P.coroot k) * P.pairing k i := by
  rw [corootForm_mul_pairing, corootForm_mul_pairing, corootForm_comm]

omit [Fintype J] in
private theorem pairingIn_int (i j : J) : P.pairingIn ℤ i j = P.pairing i j := by
  have := P.algebraMap_pairingIn ℤ i j
  rwa [Algebra.algebraMap_self_apply] at this

/-- The two pairings of two roots that are not proportional, in a reduced root datum. -/
theorem pairing_pairing_mem [P.IsReduced] {i j : J} (h1 : P.root i ≠ P.root j)
    (h2 : P.root i ≠ -P.root j) :
    (P.pairing i j, P.pairing j i) ∈
      ({(0, 0), (1, 1), (-1, -1), (1, 2), (2, 1), (-1, -2), (-2, -1), (1, 3), (3, 1), (-1, -3),
        (-3, -1)} : Set (ℤ × ℤ)) := by
  have := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' i j h1 h2
  rwa [pairingIn_int, pairingIn_int] at this

section Base

variable (b : P.Base)

omit [Fintype J] in
/-- If `α_i^∨` is nonnegative on the simple roots, it is nonnegative on the positive roots. -/
theorem pairing_nonneg_of_isPos {i : J} (hdom : ∀ j ∈ b.support, 0 ≤ P.pairing j i)
    {k : J} (hk : b.IsPos k) : 0 ≤ P.pairing k i := by
  obtain ⟨f, -, hf, heq⟩ := b.exists_root_eq_sum_int k
  have hh := Base.height_eq_sum heq
  have hsum : P.pairing k i = ∑ j ∈ b.support, f j * P.pairing j i := by
    rw [← root_coroot_eq_pairing, heq]
    simp [map_sum, LinearMap.sum_apply, root_coroot_eq_pairing]
  rcases hf with hf | hf
  · rw [hsum]
    exact Finset.sum_nonneg fun j hj => mul_nonneg (hf.le j) (hdom j hj)
  · exfalso
    rw [Base.isPos_iff, hh] at hk
    have : ∑ j ∈ b.support, f j ≤ 0 := Finset.sum_nonpos fun j _ => hf.le j
    omega

open Classical in
/-- The pairings of the positive roots with a simple coroot add up to `2`. -/
theorem sum_isPos_pairing_simple [P.IsReduced] {l : J} (hl : l ∈ b.support) :
    ∑ k ∈ Finset.univ.filter b.IsPos, P.pairing k l = 2 := by
  have hpos : b.IsPos l := Base.isPos_of_mem_support hl
  have hmem : l ∈ Finset.univ.filter b.IsPos := by simp [hpos]
  rw [← Finset.add_sum_erase _ _ hmem, pairing_same]
  have hsum : ∑ k ∈ (Finset.univ.filter b.IsPos).erase l, P.pairing k l = 0 := by
    have hinv : ∀ k, P.pairing k l + P.pairing (P.reflectionPerm l k) l = 0 := by
      intro k
      rw [← pairing_reflectionPerm, pairing_reflectionPerm_self_right, add_neg_cancel]
    refine Finset.sum_involution (fun k _ => P.reflectionPerm l k) (fun k _ => hinv k) ?_ ?_ ?_
    · intro k _ hf heq
      apply hf
      have := hinv k
      rw [heq] at this
      omega
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨fun h => ?_, hk.2.reflectionPerm hl hk.1⟩
      have hk' : k = P.reflectionPerm l l := by
        have := congrArg (P.reflectionPerm l) h
        rwa [reflectionPerm_self] at this
      have := (Base.IsPos.neg_iff_not b l).1
      rw [hk'] at hk
      exact this hk.2 hpos
    · intro k _
      exact reflectionPerm_self P l k
  rw [hsum, add_zero]

open Classical in
/-- If `|⟨β, α_i^∨⟩| ≤ 1` for all roots `β ≠ ±α_i` and `α_i^∨` is dominant for the base `b`,
then `(α_i^∨, α_i^∨) = 4 (1 + ht(α_i^∨))`, the height being taken in the dual base. -/
theorem corootForm_coroot_eq_of_long [P.IsReduced] {i : J} (hdom : ∀ j ∈ b.support, 0 ≤ P.pairing j i)
    (hlong : ∀ k, P.root k ≠ P.root i → P.root k ≠ -P.root i → |P.pairing k i| ≤ 1) :
    P.CorootForm (P.coroot i) (P.coroot i) = 4 * (1 + b.flip.height i) := by
  let := P.indexNeg
  have hneg : ∀ k, P.pairing (-k) i = -P.pairing k i := fun k =>
    pairing_reflectionPerm_self_left P k i
  have hi : b.IsPos i := by
    by_contra h
    have h' : b.IsPos (-i) := (Base.IsPos.neg_iff_not b i).2 h
    have := pairing_nonneg_of_isPos b hdom h'
    rw [hneg, pairing_same] at this
    norm_num at this
  have hsq : ∀ k, b.IsPos k →
      P.pairing k i * P.pairing k i = P.pairing k i + if k = i then 2 else 0 := by
    intro k hk
    have h0 := pairing_nonneg_of_isPos b hdom hk
    by_cases hki : k = i
    · subst hki
      simp only [pairing_same, ↓reduceIte]
      norm_num
    · simp only [hki, ↓reduceIte, add_zero]
      by_cases h1 : P.root k = P.root i
      · exact absurd (P.root.injective h1) hki
      by_cases h2 : P.root k = -P.root i
      · exfalso
        have : P.pairing k i = -2 := by
          rw [← root_coroot_eq_pairing, h2, map_neg, LinearMap.neg_apply, root_coroot_eq_pairing,
            pairing_same]
        omega
      have h3 := abs_le.1 (hlong k h1 h2)
      have : P.pairing k i = 0 ∨ P.pairing k i = 1 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
  obtain ⟨c, -, -, hc⟩ := b.flip.exists_root_eq_sum_int i
  have hht := Base.height_eq_sum hc
  simp only [Base.flip_support] at hht
  have hc' : P.coroot i = ∑ l ∈ b.support, c l • P.coroot l := hc
  have hpair : ∀ k, P.pairing k i = ∑ l ∈ b.support, c l * P.pairing k l := by
    intro k
    rw [← root_coroot_eq_pairing, hc']
    simp [map_sum, root_coroot_eq_pairing]
  have hsum : ∑ k ∈ Finset.univ.filter b.IsPos, P.pairing k i = 2 * b.flip.height i := by
    simp_rw [hpair]
    rw [Finset.sum_comm, hht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.mul_sum, sum_isPos_pairing_simple b hl]
    ring
  have hsplit : ∑ k, P.pairing k i * P.pairing k i =
      2 * ∑ k ∈ Finset.univ.filter b.IsPos, P.pairing k i * P.pairing k i := by
    have h1 : ∀ k, P.pairing k i * P.pairing k i =
        (if b.IsPos k then P.pairing k i * P.pairing k i else 0) +
          (if b.IsPos (-k) then P.pairing (-k) i * P.pairing (-k) i else 0) := by
      intro k
      rw [hneg]
      by_cases hk : b.IsPos k
      · have : ¬ b.IsPos (-k) := fun h => ((Base.IsPos.neg_iff_not b k).1 h) hk
        simp only [hk, this, ↓reduceIte, add_zero]
      · have : b.IsPos (-k) := (Base.IsPos.neg_iff_not b k).2 hk
        simp only [hk, this, ↓reduceIte, zero_add, neg_mul_neg]
    have h2 : ∑ k, (if b.IsPos (-k) then P.pairing (-k) i * P.pairing (-k) i else 0) =
        ∑ k, (if b.IsPos k then P.pairing k i * P.pairing k i else 0) :=
      Equiv.sum_comp (Equiv.neg J) (fun k => if b.IsPos k then P.pairing k i * P.pairing k i else 0)
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, h2, Finset.sum_filter]
    ring
  rw [corootForm_coroot_self, hsplit]
  have hpos_sq : ∑ k ∈ Finset.univ.filter b.IsPos, P.pairing k i * P.pairing k i =
      ∑ k ∈ Finset.univ.filter b.IsPos, P.pairing k i + 2 := by
    rw [Finset.sum_congr rfl fun k hk => hsq k (Finset.mem_filter.1 hk).2, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp [hi]
  rw [hpos_sq, hsum]
  ring

end Base

/-- The Coxeter bound of a base bounds one plus every height. -/
theorem height_add_one_le_coxeterBound (c : P.Base) (i : J) :
    (c.height i + 1).toNat ≤ Ngo.coxeterBound c := by
  let := Fintype.ofFinite J
  unfold Ngo.coxeterBound
  exact Finset.le_sup (f := fun a => (c.height a + 1).toNat) (Finset.mem_univ i)

/-- **The square length of a coroot is prime to `p`.** For a reduced finite root datum and a
prime `p` with `3 (h_c - 1) < p` for the Coxeter bound `h_c` of every base `c` of the dual root
datum, `p` does not divide `(α^∨, α^∨) = ∑_β ⟨β, α^∨⟩²`. -/
theorem not_dvd_corootForm_coroot [P.IsReduced] {p : ℕ} (hp : p.Prime)
    (hcox : ∀ c : P.flip.Base, 3 * (Ngo.coxeterBound c - 1) < p) (i : J) :
    ¬ (p : ℤ) ∣ P.CorootForm (P.coroot i) (P.coroot i) := by
  have h3 : 3 < p := by
    let c := (RootDatumCoweightFace.coweightFace P (P.coroot i)).base.flip
    let := P.flip.indexNeg
    have h1 := height_add_one_le_coxeterBound c i
    have h2 := height_add_one_le_coxeterBound c (-i)
    rw [Base.height_reflectionPerm_self] at h2
    have h0 := c.height_ne_zero i
    have := hcox c
    omega
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  suffices H : ∀ n : ℕ, ∀ i : J, (P.CorootForm (P.coroot i) (P.coroot i)).toNat ≤ n →
      ¬ (p : ℤ) ∣ P.CorootForm (P.coroot i) (P.coroot i) from H _ i le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hin hdvd
  by_cases hlong : ∀ k, P.root k ≠ P.root i → P.root k ≠ -P.root i → |P.pairing k i| ≤ 1
  · let C := RootDatumCoweightFace.coweightFace P (P.coroot i)
    have hdom : ∀ j ∈ C.base.support, 0 ≤ P.pairing j i :=
      RootDatumFaceHeight.face_dominant C
    have hQ := corootForm_coroot_eq_of_long C.base hdom hlong
    have h4 := four_le_corootForm_coroot (P := P) i
    have hb := height_add_one_le_coxeterBound C.base.flip i
    have hc := hcox C.base.flip
    rw [hQ] at hdvd h4
    rcases hpZ.dvd_or_dvd hdvd with h | h
    · have := Int.le_of_dvd (by norm_num) h
      have hp4 : p = 4 := by omega
      subst hp4
      norm_num at hp
    · have := Int.le_of_dvd (by omega) h
      omega
  · simp only [not_forall, not_le] at hlong
    obtain ⟨k, hk1, hk2, hk⟩ := hlong
    have hmem := pairing_pairing_mem (P := P) hk1 hk2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    have hrel := corootForm_mul_pairing_comm (P := P) i k
    have h4k := four_le_corootForm_coroot (P := P) k
    rw [lt_abs] at hk
    obtain ⟨m, hm, hQ⟩ : ∃ m : ℤ, (m = 2 ∨ m = 3) ∧
        P.CorootForm (P.coroot i) (P.coroot i) =
          m * P.CorootForm (P.coroot k) (P.coroot k) := by
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1] at hk hrel <;> rw [h2] at hrel <;>
        first
          | (exfalso; omega)
          | exact ⟨2, Or.inl rfl, by omega⟩
          | exact ⟨3, Or.inr rfl, by omega⟩
    rw [hQ] at hdvd hin
    rcases hpZ.dvd_or_dvd hdvd with h | h
    · have := Int.le_of_dvd (by omega) h
      omega
    · rcases hm with rfl | rfl
      · exact ih _ (by omega) k le_rfl h
      · exact ih _ (by omega) k le_rfl h

end Langlands.LinearAlgebra.CorootLengthPrime
