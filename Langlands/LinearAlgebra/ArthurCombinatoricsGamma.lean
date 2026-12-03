import Langlands.LinearAlgebra.ArthurCombinatoricsPartition
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear

/-! # Arthur's functions `Γ'_Q^P(H, X)`

Arthur, *The trace formula in invariant form* (1981), §2, pp.13–14, in the relative form for
standard parabolic subgroups `Q ⊆ P`. For `Θ_Q ⊆ Θ_P` and `H, X ∈ 𝔞_0^G`,

`Γ'^P_Q(H, X) = ∑_{Q ⊆ R ⊆ P} (−1)^{dim 𝔞_R^P} τ_Q^R(H) τ̂_R^P(H − X)`.

* `gammaPrime`: the function.
* `gammaPrime_eq_prod`: the product formula
  `Γ'^P_Q(H, X) = ∏_{α ∈ Δ_Q^P} ([α(H_Q) > 0] − [ϖ_α(H − X) > 0])`.
* `gammaPrime_ne_zero_iff`: `Γ'^P_Q(H, X) ≠ 0` exactly when, for every `α ∈ Δ_Q^P`,
  `α(H_Q) > 0` is equivalent to `ϖ_α(H − X) ≤ 0`.
* `sum_tauHat_mul_tau_eq`: `∑_{Q ⊆ R ⊆ S} (−1)^{dim 𝔞_Q^R} τ̂_Q^R(H) τ_R^S(H) = δ_{Q,S}`
  (Langlands' combinatorial lemma at `Λ = 0`).
* `tauHat_sub_eq_sum_gammaPrime`: the defining relation of Arthur's text,
  `τ̂_Q^P(H − X) = ∑_{Q ⊆ R ⊆ P} (−1)^{dim 𝔞_R^P} τ̂_Q^R(H) Γ'^P_R(H, X)`.
* `exists_abs_root'_le_of_gammaPrime_ne_zero`: Arthur's Lemma 2.1 in a linear form: there is
  `C` such that `Γ'^P_Q(H, X) ≠ 0` implies `|α(H_Q)| ≤ C ∑_{β ∈ Δ_Q^P} |ϖ_β(X)|` for every
  `α ∈ Δ_Q^P`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.ArthurCombinatorics

open Finset

variable {ι M N : Type*} [DecidableEq ι] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)

/-- Arthur's `Γ'^P_Q(H, X) = ∑_{Q ⊆ R ⊆ P} (−1)^{dim 𝔞_R^P} τ_Q^R(H) τ̂_R^P(H − X)` (Arthur 1981,
§2), for `Θ_Q ⊆ Θ_P`; `dim 𝔞_R^P = |Θ_P ∖ Θ_R|`. -/
def gammaPrime (ΘQ ΘP : Finset ι) (H X : N) : ℤ :=
  ∑ ΘR ∈ ΘP.powerset.filter (ΘQ ⊆ ·),
    (-1) ^ (ΘP \ ΘR).card * tau P ΘQ ΘR H * tauHat P ΘR ΘP (H - X)

/-- **The product formula for `Γ'`.** For `Θ_Q ⊆ Θ_P`,
`Γ'^P_Q(H, X) = ∏_{i ∈ Θ_P ∖ Θ_Q} ([α_i(H_Q) > 0] − [ϖ^P_i(H − X) > 0])`. -/
theorem gammaPrime_eq_prod {ΘQ ΘP : Finset ι} (hQP : ΘQ ⊆ ΘP) (H X : N) :
    gammaPrime P ΘQ ΘP H X =
      ∏ i ∈ ΘP \ ΘQ, ((if 0 < P.root' i (levelProjection P ΘQ H) then 1 else 0) -
        (if 0 < weightCoordinate P ΘP i (H - X) then 1 else 0)) := by
  have hprod : ∏ i ∈ ΘP \ ΘQ, ((if 0 < P.root' i (levelProjection P ΘQ H) then (1 : ℤ) else 0) -
        (if 0 < weightCoordinate P ΘP i (H - X) then 1 else 0)) =
      ∑ t ∈ (ΘP \ ΘQ).powerset,
        (∏ i ∈ t, (if 0 < P.root' i (levelProjection P ΘQ H) then (1 : ℤ) else 0)) *
          ∏ i ∈ (ΘP \ ΘQ) \ t, (-(if 0 < weightCoordinate P ΘP i (H - X) then 1 else 0)) := by
    simp_rw [sub_eq_add_neg]
    exact Finset.prod_add _ _ _
  rw [hprod, gammaPrime]
  apply Finset.sum_nbij' (fun ΘR => ΘR \ ΘQ) (fun t => ΘQ ∪ t)
  · intro ΘR hR
    obtain ⟨hRP, -⟩ := mem_filter.mp hR
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hRP) le_rfl)
  · intro t ht
    have ht' := mem_powerset.mp ht
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hQP (ht'.trans sdiff_subset)),
      subset_union_left⟩
  · intro ΘR hR
    exact union_sdiff_of_subset (mem_filter.mp hR).2
  · intro t ht
    have ht' := mem_powerset.mp ht
    have hdisj : Disjoint ΘQ t := by
      rw [disjoint_iff_ne]
      rintro x hx y hy rfl
      exact (mem_sdiff.mp (ht' hy)).2 hx
    exact union_sdiff_cancel_left hdisj
  · intro ΘR hR
    obtain ⟨hRP, hQR⟩ := mem_filter.mp hR
    have hRP := mem_powerset.mp hRP
    have hset : (ΘP \ ΘQ) \ (ΘR \ ΘQ) = ΘP \ ΘR := by
      ext x
      simp only [mem_sdiff]
      constructor
      · rintro ⟨⟨hxP, hxQ⟩, hxRQ⟩
        exact ⟨hxP, fun hxR => hxRQ ⟨hxR, hxQ⟩⟩
      · rintro ⟨hxP, hxR⟩
        exact ⟨⟨hxP, fun hxQ => hxR (hQR hxQ)⟩, fun h => hxR h.1⟩
    rw [hset, prod_neg, prod_boole, prod_boole]
    simp only [tau, tauHat]
    ring

/-- `Γ'^P_Q(H, X) ≠ 0` exactly when, for every `i ∈ Θ_P ∖ Θ_Q`, `α_i(H_Q) > 0` is equivalent to
`ϖ^P_i(H − X) ≤ 0`. -/
theorem gammaPrime_ne_zero_iff {ΘQ ΘP : Finset ι} (hQP : ΘQ ⊆ ΘP) (H X : N) :
    gammaPrime P ΘQ ΘP H X ≠ 0 ↔
      ∀ i ∈ ΘP \ ΘQ, (0 < P.root' i (levelProjection P ΘQ H) ↔
        weightCoordinate P ΘP i (H - X) ≤ 0) := by
  rw [gammaPrime_eq_prod P hQP, prod_ne_zero_iff]
  refine forall₂_congr fun i _ => ?_
  by_cases h1 : 0 < P.root' i (levelProjection P ΘQ H) <;>
    by_cases h2 : 0 < weightCoordinate P ΘP i (H - X)
  · rw [ite_eq_left h1, ite_eq_left h2]
    constructor
    · intro hne
      exact absurd (sub_self _) hne
    · intro hiff
      exact absurd (hiff.mp h1) (not_le.mpr h2)
  · rw [ite_eq_left h1, ite_eq_right h2]
    constructor
    · intro _
      exact iff_of_true h1 (not_lt.mp h2)
    · intro _
      norm_num
  · rw [ite_eq_right h1, ite_eq_left h2]
    constructor
    · intro _
      exact iff_of_false h1 (not_le.mpr h2)
    · intro _
      norm_num
  · rw [ite_eq_right h1, ite_eq_right h2]
    constructor
    · intro hne
      exact absurd (sub_self _) hne
    · intro hiff
      exact absurd (hiff.mpr (not_lt.mp h2)) h1

section Base

variable {P} [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] (b : P.Base)

/-- **Langlands' combinatorial lemma at `Λ = 0`** (Arthur 1978, Lemma 6.3): for `Θ_Q ⊆ Θ_S`,
`∑_{Θ_Q ⊆ Θ_R ⊆ Θ_S} (−1)^{|Θ_R ∖ Θ_Q|} τ̂_Q^R(H) τ_R^S(H)` is `1` if `Θ_Q = Θ_S` and `0`
otherwise. -/
theorem sum_tauHat_mul_tau_eq {ΘQ ΘS : Finset ι} (hQS : ΘQ ⊆ ΘS) (hS : ΘS ⊆ b.support) (H : N) :
    ∑ ΘR ∈ ΘS.powerset.filter (ΘQ ⊆ ·),
        (-1 : ℤ) ^ (ΘR \ ΘQ).card * tauHat P ΘQ ΘR H * tau P ΘR ΘS H =
      if ΘQ = ΘS then 1 else 0 := by
  have hchar (A B : Finset ι) :
      epsilon P A B (0 : M) * phi P A B 0 H = (-1 : ℤ) ^ (B \ A).card * tauHat P A B H := by
    simp [epsilon, phi, tauHat, corootValue]
  have hsum := langlandsCombinatorial_eq (b := b) ΘQ (0 : M) H ΘS hQS hS
  simp only [hchar] at hsum
  rw [hsum]
  by_cases he : ΘQ = ΘS
  · subst he
    simp
  · have hn : ∃ i ∈ ΘS \ ΘQ, corootValue P ΘQ (0 : M) i ≤ 0 := by
      obtain ⟨j, hjS, hjQ⟩ := not_subset.mp fun h => he (Subset.antisymm hQS h)
      exact ⟨j, mem_sdiff.mpr ⟨hjS, hjQ⟩, by simp [corootValue]⟩
    rw [ite_eq_left hn, ite_eq_right he]

omit [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] in
/-- The signs in the inversion of `Γ'`: for `Θ_Q ⊆ Θ_R ⊆ Θ_S ⊆ Θ_P`,
`(−1)^{|Θ_P ∖ Θ_R|} (−1)^{|Θ_P ∖ Θ_S|} = (−1)^{|Θ_S ∖ Θ_Q|} (−1)^{|Θ_R ∖ Θ_Q|}`. -/
theorem neg_one_pow_sdiff_mul {ΘQ ΘR ΘS ΘP : Finset ι} (hQR : ΘQ ⊆ ΘR) (hRS : ΘR ⊆ ΘS)
    (hSP : ΘS ⊆ ΘP) :
    (-1 : ℤ) ^ (ΘP \ ΘR).card * (-1) ^ (ΘP \ ΘS).card =
      (-1) ^ (ΘS \ ΘQ).card * (-1) ^ (ΘR \ ΘQ).card := by
  have hsq : ∀ k : ℕ, ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := fun k => by
    rw [← mul_pow]; norm_num
  rw [card_sdiff_trans hRS hSP, card_sdiff_trans hQR hRS, pow_add, pow_add]
  linear_combination ((-1 : ℤ) ^ (ΘS \ ΘR).card) * hsq (ΘP \ ΘS).card -
    ((-1 : ℤ) ^ (ΘS \ ΘR).card) * hsq (ΘR \ ΘQ).card

/-- **The defining relation of `Γ'`** (Arthur 1981, §2): for `Θ_Q ⊆ Θ_P ⊆ Δ_0`,
`τ̂_Q^P(H − X) = ∑_{Q ⊆ R ⊆ P} (−1)^{dim 𝔞_R^P} τ̂_Q^R(H) Γ'^P_R(H, X)`. -/
theorem tauHat_sub_eq_sum_gammaPrime {ΘQ ΘP : Finset ι} (hQP : ΘQ ⊆ ΘP) (hP : ΘP ⊆ b.support)
    (H X : N) :
    tauHat P ΘQ ΘP (H - X) =
      ∑ ΘR ∈ ΘP.powerset.filter (ΘQ ⊆ ·),
        (-1) ^ (ΘP \ ΘR).card * tauHat P ΘQ ΘR H * gammaPrime P ΘR ΘP H X := by
  simp only [gammaPrime, mul_sum]
  rw [sum_comm' (t' := ΘP.powerset.filter (ΘQ ⊆ ·)) (s' := fun ΘS => ΘS.powerset.filter (ΘQ ⊆ ·))]
  · have key : ∀ ΘS ∈ ΘP.powerset.filter (ΘQ ⊆ ·),
        ∑ ΘR ∈ ΘS.powerset.filter (ΘQ ⊆ ·),
          (-1 : ℤ) ^ (ΘP \ ΘR).card * tauHat P ΘQ ΘR H *
            ((-1) ^ (ΘP \ ΘS).card * tau P ΘR ΘS H * tauHat P ΘS ΘP (H - X)) =
        if ΘQ = ΘS then tauHat P ΘS ΘP (H - X) else 0 := by
      intro ΘS hS
      obtain ⟨hSP, hQS⟩ := mem_filter.mp hS
      have hSP := mem_powerset.mp hSP
      have hterm : ∀ ΘR ∈ ΘS.powerset.filter (ΘQ ⊆ ·),
          (-1 : ℤ) ^ (ΘP \ ΘR).card * tauHat P ΘQ ΘR H *
            ((-1) ^ (ΘP \ ΘS).card * tau P ΘR ΘS H * tauHat P ΘS ΘP (H - X)) =
          ((-1) ^ (ΘS \ ΘQ).card * tauHat P ΘS ΘP (H - X)) *
            ((-1) ^ (ΘR \ ΘQ).card * tauHat P ΘQ ΘR H * tau P ΘR ΘS H) := by
        intro ΘR hR
        obtain ⟨hRS, hQR⟩ := mem_filter.mp hR
        have hs := neg_one_pow_sdiff_mul hQR (mem_powerset.mp hRS) hSP
        linear_combination (tauHat P ΘQ ΘR H * tau P ΘR ΘS H * tauHat P ΘS ΘP (H - X)) * hs
      rw [sum_congr rfl hterm, ← mul_sum, sum_tauHat_mul_tau_eq b hQS (hSP.trans hP) H]
      split_ifs with he
      · subst he
        simp
      · simp
    rw [sum_congr rfl key, sum_ite_eq]
    rw [ite_eq_left (mem_filter.mpr ⟨mem_powerset.mpr hQP, le_rfl⟩)]
  · intro ΘR ΘS
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hRP, hQR⟩, hSP, hRS⟩
      exact ⟨⟨hRS, hQR⟩, hSP, hQR.trans hRS⟩
    · rintro ⟨⟨hRS, hQR⟩, hSP, hQS⟩
      exact ⟨⟨hRS.trans hSP, hQR⟩, hSP, hRS⟩

end Base

section Support

variable {P} [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] (b : P.Base)

omit [DecidableEq ι] [P.IsRootSystem] [P.IsCrystallographic] in
/-- For the canonical form `B = P.CorootForm` on the coweight space,
`B(α_k^∨, y) = (B(α_k^∨, α_k^∨) / 2) α_k(y)`. -/
theorem corootForm_coroot_apply (k : ι) (y : N) :
    P.CorootForm (P.coroot k) y = P.CorootForm (P.coroot k) (P.coroot k) / 2 * P.root' k y := by
  have h := congrArg (fun m => P.toLinearMap m y) (P.corootForm_self_smul_root k)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_nsmul, nsmul_eq_mul,
    P.toLinearMap_apply_CoPolarization] at h
  simp only [Nat.cast_ofNat] at h
  linarith

omit [DecidableEq ι] [P.IsRootSystem] [P.IsCrystallographic] in
/-- `B(α_k^∨, α_k^∨) > 0` for the canonical form `B = P.CorootForm`. -/
theorem corootForm_coroot_self_pos (k : ι) : 0 < P.CorootForm (P.coroot k) (P.coroot k) := by
  rw [RootPairing.corootForm_apply_apply]
  have h := single_le_sum (f := fun j => P.root' j (P.coroot k) * P.root' j (P.coroot k))
    (fun j _ => mul_self_nonneg _) (mem_univ k)
  have h2 : P.root' k (P.coroot k) = 2 := by
    rw [RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same]
  simp only [h2] at h
  linarith

omit [DecidableEq ι] [P.IsRootSystem] [P.IsCrystallographic] in
/-- `α_k(y)² ≤ B(y, y)` for the canonical form `B = P.CorootForm`. -/
theorem root'_mul_self_le_corootForm (k : ι) (y : N) :
    P.root' k y * P.root' k y ≤ P.CorootForm y y := by
  rw [RootPairing.corootForm_apply_apply]
  exact single_le_sum (f := fun j => P.root' j y * P.root' j y) (fun j _ => mul_self_nonneg _)
    (mem_univ k)

omit [P.IsCrystallographic] in
/-- **Arthur 1981, Lemma 2.1, in a linear form.** For `Θ_Q ⊆ Θ_P ⊆ Δ_0` there is `C ≥ 0` such
that `Γ'^P_Q(H, X) ≠ 0` implies `|α_i(H_Q)| ≤ C ∑_{j ∈ Θ_P ∖ Θ_Q} |ϖ^P_j(X)|` for every
`i ∈ Θ_P ∖ Θ_Q`.

Proof: let `h = H_Q − H_P ∈ 𝔞_Q^P` and `B` the canonical form. Then
`B(h, h) = ∑_{k ∈ Θ_P ∖ Θ_Q} d_k ϖ^P_k(h) α_k(h)` with `d_k = B(α_k^∨, α_k^∨)/2 > 0`, and on the
support of `Γ'` every term satisfies `ϖ_k(h) α_k(h) ≤ ϖ_k(X) α_k(h)`. With `m = max_k |α_k(h)|`,
`m² ≤ B(h, h) ≤ (∑_k d_k |ϖ_k(X)|) m`. -/
theorem exists_abs_root'_le_of_gammaPrime_ne_zero {ΘQ ΘP : Finset ι} (hQP : ΘQ ⊆ ΘP)
    (hP : ΘP ⊆ b.support) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H X : N, gammaPrime P ΘQ ΘP H X ≠ 0 →
      ∀ i ∈ ΘP \ ΘQ, |P.root' i (levelProjection P ΘQ H)| ≤
        C * ∑ j ∈ ΘP \ ΘQ, |weightCoordinate P ΘP j X| := by
  set d : ι → ℝ := fun k => P.CorootForm (P.coroot k) (P.coroot k) / 2 with hd_def
  have hd : ∀ k, 0 < d k := fun k => by
    simp only [hd_def]
    linarith [corootForm_coroot_self_pos (P := P) k]
  have hB : ∀ k y, P.CorootForm (P.coroot k) y = d k * P.root' k y := fun k y =>
    corootForm_coroot_apply k y
  refine ⟨∑ k ∈ ΘP \ ΘQ, d k, sum_nonneg fun k _ => (hd k).le, ?_⟩
  intro H X hΓ i hi
  have hQb : ΘQ ⊆ b.support := hQP.trans hP
  have hroot_of_mem {Θ : Finset ι} {Z : N} (hZ : Z ∈ rootAnnihilator P Θ) {k : ι}
      (hk : k ∈ Θ) : P.root' k Z = 0 := by
    have := (Submodule.mem_iInf _).mp hZ k
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp this hk)
  set h : N := levelProjection P ΘQ H - levelProjection P ΘP H with hh
  have hc : ∀ k ∈ ΘP, P.root' k h = P.root' k (levelProjection P ΘQ H) := fun k hk => by
    rw [hh, map_sub, hroot_of_mem (levelProjection_mem_rootAnnihilator b hP H) hk, sub_zero]
  have hb : ∀ k ∈ ΘQ, P.root' k h = 0 := fun k hk => by
    rw [hc k (hQP hk), hroot_of_mem (levelProjection_mem_rootAnnihilator b hQb H) hk]
  have hwQ : ∀ k ∈ ΘP \ ΘQ, corootSpan P ΘQ ≤ LinearMap.ker (weightCoordinate P ΘP k) := by
    intro k hk
    rw [corootSpan, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rw [weightCoordinate_coroot b hP (mem_sdiff.mp hk).1 (hQP hj), ite_eq_right]
    rintro rfl
    exact (mem_sdiff.mp hk).2 hj
  have hw : ∀ k ∈ ΘP \ ΘQ, weightCoordinate P ΘP k h = weightCoordinate P ΘP k H := by
    intro k hk
    have h1 : weightCoordinate P ΘP k (H - levelProjection P ΘQ H) = 0 :=
      hwQ k hk (sub_levelProjection_mem_corootSpan ΘQ H)
    have h2 : weightCoordinate P ΘP k (levelProjection P ΘP H) = 0 :=
      weightCoordinate_eq_zero_of_mem_rootAnnihilator k (levelProjection_mem_rootAnnihilator b hP H)
    rw [map_sub] at h1
    rw [hh, map_sub, h2]
    linarith
  have hspan : h ∈ corootSpan P ΘP := by
    have e : h = (H - levelProjection P ΘP H) - (H - levelProjection P ΘQ H) := by
      rw [hh]; abel
    rw [e]
    exact Submodule.sub_mem _ (sub_levelProjection_mem_corootSpan ΘP H)
      (corootSpan_mono hQP (sub_levelProjection_mem_corootSpan ΘQ H))
  have hexp : h = ∑ j : ΘP, weightCoordinate P ΘP j h • P.coroot j := by
    have := levelProjection_eq_zero_of_mem_corootSpan b hP hspan
    simp only [levelProjection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply] at this
    exact sub_eq_zero.mp this
  have hBhh : P.CorootForm h h =
      ∑ k ∈ ΘP \ ΘQ, d k * (weightCoordinate P ΘP k h * P.root' k h) := by
    have e1 : P.CorootForm h h =
        ∑ j : ΘP, weightCoordinate P ΘP j h * (d j * P.root' j h) := by
      calc P.CorootForm h h =
            P.CorootForm (∑ j : ΘP, weightCoordinate P ΘP j h • P.coroot j) h := by
              rw [← hexp]
        _ = _ := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            hB]
    rw [e1, sum_coe_sort ΘP (fun j => weightCoordinate P ΘP j h * (d j * P.root' j h)),
      ← sum_sdiff hQP]
    rw [sum_eq_zero (s := ΘQ) fun k hk => by rw [hb k hk]; ring, add_zero]
    exact sum_congr rfl fun k _ => by ring
  have hterm : ∀ k ∈ ΘP \ ΘQ, weightCoordinate P ΘP k h * P.root' k h ≤
      weightCoordinate P ΘP k X * P.root' k h := by
    intro k hk
    have hiff := (gammaPrime_ne_zero_iff P hQP H X).mp hΓ k hk
    rw [map_sub] at hiff
    rw [hw k hk, hc k (mem_sdiff.mp hk).1]
    by_cases hpos : 0 < P.root' k (levelProjection P ΘQ H)
    · have h1 := hiff.mp hpos
      nlinarith
    · have h1 : ¬ (weightCoordinate P ΘP k H - weightCoordinate P ΘP k X ≤ 0) :=
        fun h' => hpos (hiff.mpr h')
      push Not at h1 hpos
      nlinarith
  obtain ⟨k₀, hk₀, hmax⟩ := (ΘP \ ΘQ).exists_max_image (fun k => |P.root' k h|) ⟨i, hi⟩
  set m := |P.root' k₀ h| with hm
  set E := ∑ k ∈ ΘP \ ΘQ, d k * |weightCoordinate P ΘP k X| with hE
  have hE0 : 0 ≤ E := sum_nonneg fun k _ => mul_nonneg (hd k).le (abs_nonneg _)
  have hBE : P.CorootForm h h ≤ E * m := by
    rw [hBhh, hE, sum_mul]
    refine sum_le_sum fun k hk => ?_
    calc d k * (weightCoordinate P ΘP k h * P.root' k h)
        ≤ d k * (weightCoordinate P ΘP k X * P.root' k h) :=
          mul_le_mul_of_nonneg_left (hterm k hk) (hd k).le
      _ ≤ d k * (|weightCoordinate P ΘP k X| * |P.root' k h|) := by
          refine mul_le_mul_of_nonneg_left ?_ (hd k).le
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ d k * |weightCoordinate P ΘP k X| * m := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hmax k hk) (abs_nonneg _)) (hd k).le
  have hm2 : m * m ≤ E * m := by
    have := root'_mul_self_le_corootForm (P := P) k₀ h
    rw [hm, abs_mul_abs_self]
    linarith
  have hmE : m ≤ E := by
    by_cases hm0 : m = 0
    · rw [hm0]; exact hE0
    · have hmpos : 0 < m := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hm0)
      exact le_of_mul_le_mul_right hm2 hmpos
  have hEC : E ≤ (∑ k ∈ ΘP \ ΘQ, d k) * ∑ j ∈ ΘP \ ΘQ, |weightCoordinate P ΘP j X| := by
    rw [hE, mul_sum]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact single_le_sum (fun j _ => (hd j).le) hk
  calc |P.root' i (levelProjection P ΘQ H)| = |P.root' i h| := by
        rw [hc i (mem_sdiff.mp hi).1]
    _ ≤ m := hmax i hi
    _ ≤ E := hmE
    _ ≤ _ := hEC

end Support

end Langlands.ArthurCombinatorics
