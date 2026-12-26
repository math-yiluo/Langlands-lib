import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasure
import Langlands.Endoscopy.Classical.TitsSplitBC

/-! # Root vectors of `Sp_{2n}` and `SO_{2n+1}` under monomial isometries

A monomial matrix `W` that preserves the Gram matrix `gram b n K`, and whose coefficients are
signs times `2^{e(ρ j) - e(j)}` for the lattice exponents `e = latticeExp b n`, permutes the
Chevalley root vectors `rootVector b n K q` up to sign (`exists_conj_rootVector`). The Tits
matrices of signed permutations satisfy the hypothesis on the coefficients (`tits_coeff_sp`,
`tits_coeff_oddSO`).
-/

noncomputable section

open Matrix

namespace Langlands.Endoscopy.GenericIntertwining

namespace SplitBCArthurMeasure

open SplitBC

universe u

variable {b : Family} {n : ℕ} {K : Type u} [Field K]

/-- The sign `J_{i i'}` of the antidiagonal entry in row `i` of the Gram matrix. -/
def gramSign (b : Family) (n : ℕ) (K : Type u) [Field K] (i : Index b n) : K :=
  if b = .sp ∧ n ≤ i.val then -1 else 1

theorem gram_apply (i j : Index b n) :
    gram b n K i j = if j = i.rev then gramSign b n K i else 0 := rfl

theorem gramSign_mul_self (i : Index b n) : gramSign b n K i * gramSign b n K i = 1 := by
  unfold gramSign; split_ifs <;> simp

theorem gramSign_ne_zero (i : Index b n) : gramSign b n K i ≠ 0 := by
  unfold gramSign; split_ifs <;> simp

theorem gramSign_rev_mul (i j : Index b n) :
    gramSign b n K i.rev * gramSign b n K j.rev = gramSign b n K i * gramSign b n K j := by
  unfold gramSign
  cases b
  · have hi := i.isLt
    have hj := j.isLt
    simp only [size] at hi hj
    have hri : (i.rev : ℕ) = 2 * n - (i + 1) := Fin.val_rev i
    have hrj : (j.rev : ℕ) = 2 * n - (j + 1) := Fin.val_rev j
    simp only [true_and]
    split_ifs <;> first | ring1 | (exfalso; omega)
  · simp

theorem gram_transpose_mul_gram : (gram b n K)ᵀ * gram b n K = 1 := by
  ext x y
  rw [mul_apply, Finset.sum_eq_single x.rev]
  · simp only [transpose_apply, gram_apply, Fin.rev_rev, ite_true]
    by_cases h : y = x
    · subst h
      simp [gramSign_mul_self]
    · simp [h, one_apply_ne (Ne.symm h)]
  · intro u _ hu
    have hx : x ≠ u.rev := fun hx => hu (by rw [hx, Fin.rev_rev])
    simp only [transpose_apply, gram_apply, hx, ite_false, zero_mul]
  · simp

/-- Conjugation by an isometry of the Gram matrix commutes with the map
`skew : A ↦ A - Jᵀ Aᵀ J` (which is twice the identity on the Lie algebra, so `skew / 2` is the
projection onto it when `2` is invertible). -/
theorem skew_conj {W W' : Mat b n K} (hWW' : W * W' = 1)
    (hJ : Wᵀ * gram b n K * W = gram b n K) (A : Mat b n K) :
    W * skew b n K A * W' = skew b n K (W * A * W') := by
  have hW'W : W' * W = 1 := mul_eq_one_comm.mp hWW'
  have h1 := gram_transpose_mul_gram (b := b) (n := n) (K := K)
  have h2 : gram b n K * (gram b n K)ᵀ = 1 := mul_eq_one_comm.mp h1
  have ha : gram b n K * W' = Wᵀ * gram b n K := by
    calc gram b n K * W' = Wᵀ * gram b n K * W * W' := by rw [hJ]
      _ = Wᵀ * gram b n K := by rw [Matrix.mul_assoc (Wᵀ * gram b n K), hWW', Matrix.mul_one]
  have hW' : W' = (gram b n K)ᵀ * Wᵀ * gram b n K := by
    calc W' = (gram b n K)ᵀ * gram b n K * W' := by rw [h1, Matrix.one_mul]
      _ = (gram b n K)ᵀ * Wᵀ * gram b n K := by
        rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc]
  have hb' : W' * (gram b n K)ᵀ = (gram b n K)ᵀ * Wᵀ := by
    rw [hW', Matrix.mul_assoc, h2, Matrix.mul_one]
  have hc : (gram b n K)ᵀ = W * (gram b n K)ᵀ * Wᵀ := by
    calc (gram b n K)ᵀ = W * W' * (gram b n K)ᵀ := by rw [hWW', Matrix.one_mul]
      _ = W * (gram b n K)ᵀ * Wᵀ := by rw [Matrix.mul_assoc, hb', ← Matrix.mul_assoc]
  have hb : W * (gram b n K)ᵀ = (gram b n K)ᵀ * W'ᵀ := by
    calc W * (gram b n K)ᵀ = W * (gram b n K)ᵀ * (W' * W)ᵀ := by
          rw [hW'W, transpose_one, Matrix.mul_one]
      _ = W * (gram b n K)ᵀ * Wᵀ * W'ᵀ := by rw [transpose_mul, ← Matrix.mul_assoc]
      _ = (gram b n K)ᵀ * W'ᵀ := by rw [← hc]
  unfold skew
  rw [Matrix.mul_sub, Matrix.sub_mul, transpose_mul, transpose_mul]
  congr 1
  calc W * ((gram b n K)ᵀ * Aᵀ * gram b n K) * W' =
        (W * (gram b n K)ᵀ) * Aᵀ * (gram b n K * W') := by simp only [Matrix.mul_assoc]
    _ = (gram b n K)ᵀ * W'ᵀ * Aᵀ * (Wᵀ * gram b n K) := by rw [hb, ha]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem skew_smul (t : K) (A : Mat b n K) : skew b n K (t • A) = t • skew b n K A := by
  unfold skew
  rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- `skew (E_{xy}) = E_{xy} - J_{x x'} J_{y y'} E_{y' x'}`. -/
theorem skew_single (x y : Index b n) :
    skew b n K (single x y 1) =
      single x y 1 - (gramSign b n K x * gramSign b n K y) • single y.rev x.rev 1 := by
  unfold skew
  congr 1
  ext u v
  simp only [transpose_single, mul_apply, transpose_apply, gram_apply, single_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp only [and_self, ite_true, mul_one]
      by_cases h1 : u = y.rev <;> by_cases h2 : v = x.rev
      · simp [h1, h2, mul_comm]
      · have h2' : ¬ x.rev = v := fun h => h2 h.symm
        simp [h2, h2']
      · have h1' : ¬ y.rev = u := fun h => h1 h.symm
        simp [h1, h1']
      · have h1' : ¬ y.rev = u := fun h => h1 h.symm
        simp [h1, h1']
    · intro j₁ _ hj₁
      simp [Ne.symm hj₁]
    · simp
  · intro j _ hj
    rw [Finset.sum_eq_zero, zero_mul]
    intro j₁ _
    simp [Ne.symm hj]
  · simp

/-- `skew (E_{y'x'}) = -J_{x x'} J_{y y'} skew (E_{xy})`: the positions `(x, y)` and
`(y', x')` give the same root space. -/
theorem skew_single_rev (x y : Index b n) :
    skew b n K (single y.rev x.rev 1) =
      (-(gramSign b n K x * gramSign b n K y)) • skew b n K (single x y 1) := by
  rw [skew_single, skew_single, Fin.rev_rev, Fin.rev_rev, gramSign_rev_mul,
    mul_comm (gramSign b n K y) (gramSign b n K x)]
  have h : (gramSign b n K x * gramSign b n K y) * (gramSign b n K x * gramSign b n K y) = 1 := by
    calc _ = (gramSign b n K x * gramSign b n K x) * (gramSign b n K y * gramSign b n K y) := by
          ring
      _ = 1 := by rw [gramSign_mul_self, gramSign_mul_self, one_mul]
  rw [smul_sub, smul_smul, neg_mul, h, neg_smul, neg_smul, one_smul]
  abel

section Monomial

variable {W W' : Mat b n K} {ρ : Index b n → Index b n} {c : Index b n → K}

theorem monomial_mul_apply (hW : ∀ k l, W k l = if ρ l = k then c l else 0) (B : Mat b n K)
    (j l : Index b n) : (B * W) j l = B j (ρ l) * c l := by
  rw [mul_apply, Finset.sum_eq_single (ρ l)]
  · simp only [hW, ite_true]
  · intro m _ hm
    simp only [hW, Ne.symm hm, ite_false, mul_zero]
  · simp

theorem monomial_transpose_mul_apply (hW : ∀ k l, W k l = if ρ l = k then c l else 0)
    (B : Mat b n K) (j l : Index b n) : (Wᵀ * B) j l = c j * B (ρ j) l := by
  rw [mul_apply, Finset.sum_eq_single (ρ j)]
  · simp only [transpose_apply, hW, ite_true]
  · intro m _ hm
    simp only [transpose_apply, hW, Ne.symm hm, ite_false, zero_mul]
  · simp

theorem monomial_coeff_ne_zero (hW : ∀ k l, W k l = if ρ l = k then c l else 0)
    (hW'W : W' * W = 1) (j : Index b n) : c j ≠ 0 := by
  intro h
  have := monomial_mul_apply hW W' j j
  rw [hW'W, one_apply_eq, h, mul_zero] at this
  exact one_ne_zero this

theorem monomial_injective (hW : ∀ k l, W k l = if ρ l = k then c l else 0)
    (hW'W : W' * W = 1) : Function.Injective ρ := by
  intro j l hjl
  by_contra hne
  have h1 := monomial_mul_apply hW W' j j
  have h2 := monomial_mul_apply hW W' j l
  rw [hW'W, one_apply_eq] at h1
  rw [hW'W, one_apply_ne hne, ← hjl] at h2
  have hc := monomial_coeff_ne_zero hW hW'W l
  have h0 : W' j (ρ j) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact one_ne_zero h1
  exact mul_ne_zero h0 hc h2.symm

theorem monomial_rev (hW : ∀ k l, W k l = if ρ l = k then c l else 0)
    (hJ : Wᵀ * gram b n K * W = gram b n K) (j : Index b n) : ρ j.rev = (ρ j).rev := by
  have h := congrFun (congrFun hJ j) j.rev
  rw [monomial_mul_apply hW, monomial_transpose_mul_apply hW, gram_apply, gram_apply] at h
  by_contra hne
  simp only [hne, ite_false, mul_zero, zero_mul, ite_true] at h
  exact gramSign_ne_zero j h.symm

theorem monomial_conj_single (hW : ∀ k l, W k l = if ρ l = k then c l else 0)
    (hWW' : W * W' = 1) (i j : Index b n) :
    W * single i j (1 : K) * W' = (c i / c j) • single (ρ i) (ρ j) (1 : K) := by
  have hW'W : W' * W = 1 := mul_eq_one_comm.mp hWW'
  have hρ := monomial_injective hW hW'W
  have hcj := monomial_coeff_ne_zero hW hW'W j
  have h1 : W * single i j (1 : K) = c i • single (ρ i) j 1 := by
    ext k l
    rw [mul_apply, Finset.sum_eq_single i]
    · simp only [hW, single_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · intro m _ hm
      simp [Ne.symm hm]
    · simp
  have h2 : single (ρ i) (ρ j) (1 : K) * W = c j • single (ρ i) j 1 := by
    ext k l
    rw [monomial_mul_apply hW]
    simp only [single_apply, Matrix.smul_apply, smul_eq_mul, hρ.eq_iff]
    split_ifs <;> simp_all
  calc W * single i j 1 * W' = (c i / c j) • (single (ρ i) (ρ j) 1 * W) * W' := by
        rw [h1, h2, smul_smul, div_mul_cancel₀ _ hcj]
    _ = _ := by rw [Matrix.smul_mul, Matrix.mul_assoc, hWW', Matrix.mul_one]

end Monomial

theorem scale_ne_zero [NeZero (2 : K)] (i j : Index b n) : scale b n K i j ≠ 0 := by
  unfold scale
  split_ifs
  · exact inv_ne_zero two_ne_zero
  · exact zpow_ne_zero _ two_ne_zero

theorem scale_rev (i j : Index b n) : scale b n K j.rev i.rev = scale b n K i j := by
  unfold scale
  rw [Fin.rev_rev, Fin.rev_rev, max_comm]
  simp only [@eq_comm _ i.rev j]

theorem latticeExp_add_rev (x : Index b n) :
    latticeExp b n x + latticeExp b n x.rev = if b = .oddSO ∧ x.rev ≠ x then 1 else 0 := by
  unfold latticeExp
  cases b
  · simp
  · have hx : (x : ℕ) < 2 * n + 1 := x.isLt
    have hr : (x.rev : ℕ) = 2 * n - x := by
      rw [Fin.val_rev]
      show 2 * n + 1 - ((x : ℕ) + 1) = _
      omega
    simp only [true_and, Ne, Fin.ext_iff]
    split_ifs <;> omega

theorem scale_conj [NeZero (2 : K)] {ρ : Index b n → Index b n} (hρ : Function.Injective ρ)
    (hrev : ∀ x, ρ x.rev = (ρ x).rev) (i j : Index b n) :
    scale b n K i j * (2 : K) ^ ((latticeExp b n (ρ i) - latticeExp b n i) -
      (latticeExp b n (ρ j) - latticeExp b n j)) = scale b n K (ρ i) (ρ j) := by
  cases b
  · have he : ∀ x : Index .sp n, latticeExp .sp n x = 0 := fun x => by simp [latticeExp]
    have hiff : (ρ j = (ρ i).rev) ↔ (j = i.rev) := by rw [← hrev, hρ.eq_iff]
    simp only [scale, he, sub_zero, zpow_zero, mul_one, true_and, hiff]
  · have hd : ∀ x, latticeExp .oddSO n (ρ x) + latticeExp .oddSO n (ρ x).rev =
        latticeExp .oddSO n x + latticeExp .oddSO n x.rev := by
      intro x
      have hiff : (ρ x).rev ≠ ρ x ↔ x.rev ≠ x := by rw [← hrev, Ne, Ne, hρ.eq_iff]
      rw [latticeExp_add_rev, latticeExp_add_rev]
      simp only [hiff]
    have hdi := hd i
    have hdj := hd j
    have hne : (Family.oddSO = Family.sp) = False := by simp
    simp only [scale, hne, false_and, ite_false]
    rw [← zpow_add₀ two_ne_zero]
    congr 1
    simp only [← hrev] at hdi hdj ⊢
    have key : ∀ a b c d : ℤ, max (a - b) (c - d) = (a - b) + max 0 ((b + c) - (a + d)) := by
      intro a b c d
      rw [← max_add_add_left]
      congr 1 <;> ring
    rw [key, key, hdi, hdj]
    ring

theorem mem_roots_iff (q : Index b n × Index b n) : q ∈ roots b n ↔
    q.1 ≠ q.2 ∧ q.1.val + q.2.val + 1 ≤ size b n ∧
      ¬ (b = .oddSO ∧ q.1.val + q.2.val + 1 = size b n) := by
  simp [roots]

/-- For a position `q = (i, j)`: `q` itself if `q ∈ roots`, and `(j', i')` otherwise. This is a
position in `roots` (giving the same root space as `q`) only for suitable `q`: `rootRep_mem`
shows it for `q = (ρ i, ρ j)` with `(i, j) ∈ roots` and `ρ` injective and commuting with
`i ↦ i'`. For a diagonal position `(i, i)` the result `(i', i')` is not in `roots`. -/
def rootRep (q : Index b n × Index b n) : Index b n × Index b n :=
  if q ∈ roots b n then q else (q.2.rev, q.1.rev)

section Permutation

variable {ρ : Index b n → Index b n}

theorem rootRep_mem (hρ : Function.Injective ρ) (hrev : ∀ x, ρ x.rev = (ρ x).rev)
    {q : Index b n × Index b n} (hq : q ∈ roots b n) : rootRep (ρ q.1, ρ q.2) ∈ roots b n := by
  unfold rootRep
  split_ifs with h
  · exact h
  rw [mem_roots_iff] at hq h ⊢
  obtain ⟨hne, hle, hodd⟩ := hq
  have hne' : ρ q.1 ≠ ρ q.2 := hρ.ne hne
  have ha := (ρ q.1).isLt
  have hb := (ρ q.2).isLt
  have h1 := q.1.isLt
  have hra : ((ρ q.1).rev : ℕ) = size b n - ((ρ q.1 : ℕ) + 1) := Fin.val_rev _
  have hrb : ((ρ q.2).rev : ℕ) = size b n - ((ρ q.2 : ℕ) + 1) := Fin.val_rev _
  simp only at h ⊢
  refine ⟨fun h' => hne' (Fin.rev_injective h').symm, ?_, ?_⟩
  · by_contra hlt
    apply h
    refine ⟨hne', by omega, ?_⟩
    rintro ⟨_, _⟩
    omega
  · rintro ⟨hb', hsum⟩
    have hr : ρ q.2 = (ρ q.1).rev := Fin.ext (by rw [Fin.val_rev]; omega)
    rw [← hrev] at hr
    have h2 := hρ hr
    apply hodd ⟨hb', ?_⟩
    rw [h2, Fin.val_rev]
    omega

theorem rootRep_injective (hρ : Function.Injective ρ) (hrev : ∀ x, ρ x.rev = (ρ x).rev)
    {q q' : Index b n × Index b n} (hq : q ∈ roots b n) (hq' : q' ∈ roots b n)
    (h : rootRep (ρ q.1, ρ q.2) = rootRep (ρ q'.1, ρ q'.2)) : q = q' := by
  have key : ∀ {q q' : Index b n × Index b n}, q ∈ roots b n → q' ∈ roots b n →
      (ρ q.1, ρ q.2) = ((ρ q'.2).rev, (ρ q'.1).rev) → q = q' := by
    intro q q' hq hq' h
    simp only [Prod.mk.injEq, ← hrev] at h
    obtain ⟨h1, h2⟩ := h
    have e1 := hρ h1
    have e2 := hρ h2
    rw [mem_roots_iff] at hq hq'
    have r1 : (q.1 : ℕ) = size b n - ((q'.2 : ℕ) + 1) := by rw [e1, Fin.val_rev]
    have r2 : (q.2 : ℕ) = size b n - ((q'.1 : ℕ) + 1) := by rw [e2, Fin.val_rev]
    have := q'.1.isLt
    have := q'.2.isLt
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> omega
  unfold rootRep at h
  split_ifs at h with h1 h2 h2
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (hρ h.1) (hρ h.2)
  · exact key hq hq' h
  · exact (key hq' hq h.symm).symm
  · simp only [Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext (hρ h.2) (hρ h.1)

/-- The permutation of `roots` induced by a permutation `ρ` of the coordinates commuting with
`i ↦ i'`: `(i, j) ↦ rootRep (ρ i, ρ j)`. -/
def rootPerm (hρ : Function.Injective ρ) (hrev : ∀ x, ρ x.rev = (ρ x).rev) :
    roots b n ≃ roots b n :=
  Equiv.ofBijective (fun q => ⟨rootRep (ρ q.1.1, ρ q.1.2), rootRep_mem hρ hrev q.2⟩)
    (Finite.injective_iff_bijective.mp fun q q' h =>
      Subtype.ext (rootRep_injective hρ hrev q.2 q'.2 (congrArg Subtype.val h)))

theorem rootPerm_apply (hρ : Function.Injective ρ) (hrev : ∀ x, ρ x.rev = (ρ x).rev)
    (q : roots b n) : (rootPerm hρ hrev q).1 = rootRep (ρ q.1.1, ρ q.1.2) := rfl

end Permutation

section Conjugation

variable {W W' : Mat b n K} {ρ : Index b n → Index b n} {c : Index b n → K}

theorem conj_rootVector (hW : ∀ k l, W k l = if ρ l = k then c l else 0) (hWW' : W * W' = 1)
    (hJ : Wᵀ * gram b n K * W = gram b n K) (i j : Index b n) :
    W * rootVector b n K (i, j) * W' =
      (scale b n K i j * (c i / c j)) • skew b n K (single (ρ i) (ρ j) 1) := by
  show W * (scale b n K i j • skew b n K (single i j 1)) * W' = _
  rw [Matrix.mul_smul, Matrix.smul_mul, skew_conj hWW' hJ, monomial_conj_single hW hWW',
    skew_smul, smul_smul]

theorem scale_mul_div_coeff [NeZero (2 : K)] (hρ : Function.Injective ρ)
    (hrev : ∀ x, ρ x.rev = (ρ x).rev)
    (hc : ∀ j, ∃ s : K, s * s = 1 ∧
      c j = s * (2 : K) ^ (latticeExp b n (ρ j) - latticeExp b n j)) (i j : Index b n) :
    ∃ s : K, s * s = 1 ∧ scale b n K i j * (c i / c j) = s * scale b n K (ρ i) (ρ j) := by
  obtain ⟨si, hsi, hci⟩ := hc i
  obtain ⟨sj, hsj, hcj⟩ := hc j
  refine ⟨si / sj, ?_, ?_⟩
  · rw [div_mul_div_comm, hsi, hsj, div_one]
  · rw [hci, hcj, ← scale_conj hρ hrev i j, mul_div_mul_comm, ← zpow_sub₀ two_ne_zero]
    ring

/-- **Conjugation of the root vectors by a monomial isometry.** Let `W` be a monomial matrix,
`W e_j = c_j e_{ρ j}`, that preserves the Gram matrix, with inverse `W'`, and whose
coefficients are `c_j = ± 2^{e(ρ j) - e(j)}` for the exponents `e = latticeExp`. Then `W`
permutes the root vectors up to sign: `W X_q W' = ± X_{σ q}` for a permutation `σ` of
`roots`. -/
theorem exists_conj_rootVector [NeZero (2 : K)]
    (hW : ∀ k l, W k l = if ρ l = k then c l else 0) (hWW' : W * W' = 1)
    (hJ : Wᵀ * gram b n K * W = gram b n K)
    (hc : ∀ j, ∃ s : K, s * s = 1 ∧
      c j = s * (2 : K) ^ (latticeExp b n (ρ j) - latticeExp b n j)) :
    ∃ (σ : roots b n ≃ roots b n) (ε : roots b n → K), (∀ q, ε q = 1 ∨ ε q = -1) ∧
      ∀ q, W * rootVector b n K q.1 * W' = ε q • rootVector b n K (σ q).1 := by
  classical
  have hW'W : W' * W = 1 := mul_eq_one_comm.mp hWW'
  have hρ := monomial_injective hW hW'W
  have hrev := monomial_rev hW hJ
  have hκ := fun q : roots b n => scale_mul_div_coeff hρ hrev hc q.1.1 q.1.2
  choose κ hκ1 hκ2 using hκ
  refine ⟨rootPerm hρ hrev, fun q => if (ρ q.1.1, ρ q.1.2) ∈ roots b n then κ q else
    κ q * (-(gramSign b n K (ρ q.1.1) * gramSign b n K (ρ q.1.2))), ?_, ?_⟩
  · intro q
    dsimp only
    rw [← mul_self_eq_one_iff]
    split_ifs
    · exact hκ1 q
    · have hg : (gramSign b n K (ρ q.1.1) * gramSign b n K (ρ q.1.2)) *
          (gramSign b n K (ρ q.1.1) * gramSign b n K (ρ q.1.2)) = 1 := by
        calc _ = (gramSign b n K (ρ q.1.1) * gramSign b n K (ρ q.1.1)) *
              (gramSign b n K (ρ q.1.2) * gramSign b n K (ρ q.1.2)) := by ring
          _ = 1 := by rw [gramSign_mul_self, gramSign_mul_self, one_mul]
      calc _ = (κ q * κ q) * ((gramSign b n K (ρ q.1.1) * gramSign b n K (ρ q.1.2)) *
            (gramSign b n K (ρ q.1.1) * gramSign b n K (ρ q.1.2))) := by ring
        _ = 1 := by rw [hκ1, hg, one_mul]
  · intro q
    have hconj : W * rootVector b n K q.1 * W' = _ := conj_rootVector hW hWW' hJ q.1.1 q.1.2
    rw [hκ2] at hconj
    rw [rootPerm_apply, hconj]
    dsimp only
    unfold rootRep
    split_ifs with h
    · show _ = κ q • (scale b n K (ρ q.1.1) (ρ q.1.2) • skew b n K (single _ _ 1))
      rw [smul_smul]
    · show _ = (κ q * _) • (scale b n K (ρ q.1.2).rev (ρ q.1.1).rev •
        skew b n K (single (ρ q.1.2).rev (ρ q.1.1).rev 1))
      rw [scale_rev, skew_single_rev, smul_smul, smul_smul]
      congr 1
      have hg : (gramSign b n K (ρ q.1.1) * gramSign b n K (ρ q.1.2)) *
          (gramSign b n K (ρ q.1.1) * gramSign b n K (ρ q.1.2)) = 1 := by
        calc _ = (gramSign b n K (ρ q.1.1) * gramSign b n K (ρ q.1.1)) *
              (gramSign b n K (ρ q.1.2) * gramSign b n K (ρ q.1.2)) := by ring
          _ = 1 := by rw [gramSign_mul_self, gramSign_mul_self, one_mul]
      linear_combination (-(κ q * scale b n K (ρ q.1.1) (ρ q.1.2))) * hg

end Conjugation

section Tits

open ClassicalTits

theorem neg_one_pow_mul_self (k : ℕ) : ((-1 : K) ^ k) * ((-1) ^ k) = 1 := by
  rw [← mul_pow]
  norm_num

theorem latticeExp_oddSO (x : Index .oddSO n) :
    latticeExp .oddSO n x = if n < x.val then 1 else 0 := by
  simp [latticeExp]

theorem latticeExp_sp (x : Index .sp n) : latticeExp .sp n x = 0 := by
  simp [latticeExp]

theorem leading_odd (a : Signed n) (i : Fin n) :
    leading .odd K a i = (-1) ^ crossings a i * if a.flip i then -2 else 1 := by
  unfold leading
  split_ifs <;> rfl

theorem leading_symplectic (a : Signed n) (i : Fin n) :
    leading .symplectic K a i = (-1) ^ crossings a i * if a.flip i then -1 else 1 := by
  unfold leading
  split_ifs <;> rfl

theorem sign_mul_inv_mul_self {s L : K} (hs : s * s = 1) (hL : L * L = 1) :
    (s * L⁻¹) * (s * L⁻¹) = 1 := by
  rw [mul_mul_mul_comm, ← mul_inv, hs, hL, inv_one, one_mul]

/-- The coefficients of the Tits matrix of `Sp_{2n}` are signs. -/
theorem tits_coeff_sp (a : Signed n) (j : Index .sp n) :
    ∃ s : K, s * s = 1 ∧ coeff .symplectic K a j =
      s * (2 : K) ^ (latticeExp .sp n (row .symplectic a j) - latticeExp .sp n j) := by
  refine ⟨coeff .symplectic K a j, ?_, by simp [latticeExp]⟩
  have hl : ∀ i : Fin n, leading .symplectic K a i * leading .symplectic K a i = 1 := by
    intro i
    rw [leading_symplectic]
    split_ifs
    · linear_combination neg_one_pow_mul_self (K := K) (crossings a i)
    · linear_combination neg_one_pow_mul_self (K := K) (crossings a i)
  unfold coeff
  split_ifs with h1 h2
  · exact hl _
  · dsimp only
    refine sign_mul_inv_mul_self ?_ (hl _)
    split_ifs <;> norm_num
  · exact neg_one_pow_mul_self _

theorem latticeExp_coord_odd_of_lt {x : Coord .odd n} (h : n < x.val) :
    latticeExp .oddSO n x = 1 := by
  simp [latticeExp, h]

theorem latticeExp_coord_odd_of_le {x : Coord .odd n} (h : x.val ≤ n) :
    latticeExp .oddSO n x = 0 := by
  simp [latticeExp, not_lt.mpr h]

theorem inv_mul_self_of_mul_self {x : K} (hx : x * x = 1) : x⁻¹ * x⁻¹ = 1 := by
  rw [← mul_inv, hx, inv_one]

/-- The coefficients of the Tits matrix of `SO_{2n+1}` are `± 2^{e(ρ j) - e(j)}`, where `ρ j`
is the row of the entry in column `j` and `e = latticeExp`. -/
theorem tits_coeff_oddSO [NeZero (2 : K)] (a : Signed n) (j : Coord .odd n) :
    ∃ s : K, s * s = 1 ∧ coeff .odd K a j =
      s * (2 : K) ^ (latticeExp .oddSO n (ClassicalTits.row .odd a j) -
        latticeExp .oddSO n j) := by
  have hj : (j : ℕ) < 2 * n + 1 := j.isLt
  have hjr : (j.rev : ℕ) = 2 * n - j := by
    rw [Fin.val_rev]
    show 2 * n + 1 - ((j : ℕ) + 1) = _
    omega
  have hlr : ∀ p : Fin n, (((left .odd p).rev : Coord .odd n) : ℕ) = 2 * n - p := by
    intro p
    rw [Fin.val_rev]
    show 2 * n + 1 - ((p : ℕ) + 1) = _
    omega
  have hl : ∀ p : Fin n, ((left .odd p : Coord .odd n) : ℕ) = p := fun _ => rfl
  have hp := fun p : Fin n => p.isLt
  have hsq := neg_one_pow_mul_self (K := K)
  by_cases h1 : (j : ℕ) < n
  · have hc : coeff .odd K a j = leading .odd K a ⟨j, h1⟩ := by
      simp only [coeff, h1, ↓reduceDIte]
    have hr : ClassicalTits.row .odd a j = if a.flip ⟨j, h1⟩ then
        (left .odd (a.perm ⟨j, h1⟩)).rev else left .odd (a.perm ⟨j, h1⟩) := by
      simp only [ClassicalTits.row, h1, ↓reduceDIte]
    have hej : latticeExp .oddSO n j = 0 := latticeExp_coord_odd_of_le (by omega)
    rw [hc, hr, hej, leading_odd]
    by_cases hf : a.flip ⟨j, h1⟩
    · refine ⟨(-1) ^ crossings a ⟨j, h1⟩ * (-1), by linear_combination hsq _, ?_⟩
      have he : latticeExp .oddSO n (left .odd (a.perm ⟨j, h1⟩)).rev = 1 :=
        latticeExp_coord_odd_of_lt (by rw [hlr]; have := hp (a.perm ⟨j, h1⟩); omega)
      simp only [hf, ite_true]
      rw [he]
      norm_num
    · refine ⟨(-1) ^ crossings a ⟨j, h1⟩, hsq _, ?_⟩
      have he : latticeExp .oddSO n (left .odd (a.perm ⟨j, h1⟩)) = 0 :=
        latticeExp_coord_odd_of_le (by rw [hl]; have := hp (a.perm ⟨j, h1⟩); omega)
      simp only [hf, Bool.false_eq_true, ite_false]
      rw [he]
      norm_num
  · by_cases h2 : (j.rev : ℕ) < n
    · have hc : coeff .odd K a j = (leading .odd K a ⟨j.rev, h2⟩)⁻¹ := by
        simp only [coeff, h1, h2, ↓reduceDIte, reduceCtorEq, false_and, ite_false, one_mul]
      have hr : ClassicalTits.row .odd a j = if a.flip ⟨j.rev, h2⟩ then
          left .odd (a.perm ⟨j.rev, h2⟩) else (left .odd (a.perm ⟨j.rev, h2⟩)).rev := by
        simp only [ClassicalTits.row, h1, h2, ↓reduceDIte]
      have hej : latticeExp .oddSO n j = 1 := latticeExp_coord_odd_of_lt (by omega)
      rw [hc, hr, hej, leading_odd]
      by_cases hf : a.flip ⟨j.rev, h2⟩
      · refine ⟨((-1) ^ crossings a ⟨j.rev, h2⟩ * (-1))⁻¹,
          inv_mul_self_of_mul_self (by linear_combination hsq _), ?_⟩
        have he : latticeExp .oddSO n (left .odd (a.perm ⟨j.rev, h2⟩)) = 0 :=
          latticeExp_coord_odd_of_le (by rw [hl]; have := hp (a.perm ⟨j.rev, h2⟩); omega)
        simp only [hf, ite_true]
        rw [he, show (0 : ℤ) - 1 = -1 by norm_num, _root_.zpow_neg_one, ← mul_inv]
        congr 1
        ring
      · refine ⟨((-1) ^ crossings a ⟨j.rev, h2⟩ * 1)⁻¹,
          inv_mul_self_of_mul_self (by linear_combination hsq _), ?_⟩
        have he : latticeExp .oddSO n (left .odd (a.perm ⟨j.rev, h2⟩)).rev = 1 :=
          latticeExp_coord_odd_of_lt (by rw [hlr]; have := hp (a.perm ⟨j.rev, h2⟩); omega)
        simp only [hf, Bool.false_eq_true, ite_false]
        rw [he]
        norm_num
    · have hc : coeff .odd K a j = (-1) ^ a.flips.card := by
        simp only [coeff, h1, h2, ↓reduceDIte]
      have hr : ClassicalTits.row .odd a j = j := by
        simp only [ClassicalTits.row, h1, h2, ↓reduceDIte]
      refine ⟨(-1) ^ a.flips.card, hsq _, ?_⟩
      rw [hc, hr, sub_self, zpow_zero, mul_one]

end Tits

end SplitBCArthurMeasure

end Langlands.Endoscopy.GenericIntertwining
