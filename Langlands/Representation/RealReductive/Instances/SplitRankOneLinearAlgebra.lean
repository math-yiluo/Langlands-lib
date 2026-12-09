import Langlands.Algebra.RegularTrace
import Langlands.Representation.RealReductive.Cartan
import Langlands.Shimura.Unitary.Signature

/-! # Linear algebra for the split rank bound -/

namespace Langlands.RealReductive

open Langlands.Shimura

universe u v

theorem RealReductiveGroup.commute_of_mem_cartan_of_mem_pSpace
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsCartanSubalgebra 𝔥) {X Y : R.lieAlgebra}
    (hX : X ∈ 𝔥) (hXp : X ∈ R.pSpace) (hY : Y ∈ 𝔥) :
    Commute (X : 𝔸) (Y : 𝔸) := by
  let d : 𝔸 → 𝔸 := fun Z => (X : 𝔸) * Z - Z * (X : 𝔸)
  let tr := Langlands.Algebra.regularTrace ℝ 𝔸
  have hXdag := R.mem_pSpace.mp hXp
  have adj (Z W : 𝔸) : tr (R.dagger (d Z) * W) = tr (R.dagger Z * d W) := by
    change tr (R.dagger ((X : 𝔸) * Z - Z * (X : 𝔸)) * W) =
      tr (R.dagger Z * ((X : 𝔸) * W - W * (X : 𝔸)))
    rw [map_sub, R.dagger.apply_mul, R.dagger.apply_mul, hXdag, sub_mul, mul_sub,
      map_sub, map_sub, mul_assoc (R.dagger Z), mul_assoc (X : 𝔸),
      Langlands.Algebra.regularTrace_mul_comm ℝ 𝔸 (X : 𝔸) (R.dagger Z * W), mul_assoc]
  have square (Z : 𝔸) (hZ : d (d Z) = 0) : d Z = 0 := by
    by_contra hn
    have hp : 0 < tr (R.dagger (d Z) * d Z) := R.dagger_isPositive (d Z) hn
    rw [adj, hZ, mul_zero, map_zero] at hp
    exact (lt_irrefl 0) hp
  have kill (k : ℕ) (Z : 𝔸) (hk : d^[k] Z = 0) : d Z = 0 := by
    induction k generalizing Z with
    | zero =>
      change Z = 0 at hk
      simp [hk, d]
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      exact square Z (ih (d Z) hk)
  let _ : 𝔥.IsCartanSubalgebra := h𝔥
  obtain ⟨k, hk⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra ℝ 𝔥
  let x : 𝔥 := ⟨X, hX⟩
  let y : 𝔥 := ⟨Y, hY⟩
  let incl : 𝔥 → 𝔸 := fun Z => ((Z : R.lieAlgebra) : 𝔸)
  have semiconj : Function.Semiconj incl (LieAlgebra.ad ℝ 𝔥 x) d := fun Z => rfl
  have hy : (LieAlgebra.ad ℝ 𝔥 x)^[k] y = 0 := by
    rw [← Module.End.pow_apply, hk x, LinearMap.zero_apply]
  have hkill : d^[k] (Y : 𝔸) = 0 := by
    rw [← show incl y = (Y : 𝔸) from rfl, ← semiconj.iterate_right k y, hy]
    rfl
  exact sub_eq_zero.mp (kill k (Y : 𝔸) hkill)

private theorem entry_eq_zero_of_same_signature {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A + signatureMatrix n p * A * signatureMatrix n p = 0) {i j : Fin n}
    (hs : i.val < p ↔ j.val < p) : A i j = 0 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hA
  have h₂ : A i j + A i j = 0 := by
    by_cases hi : i.val < p
    · simpa [signatureMatrix, hi, hs.mp hi] using h
    · have hj : ¬ j.val < p := fun hj => hi (hs.mpr hj)
      simpa [signatureMatrix, hi, hj] using h
  rw [← two_mul] at h₂
  exact (mul_eq_zero.mp h₂).resolve_left (by norm_num)

/-- In a definite block, a matrix anticommuting with the signature has all entries zero. -/
theorem matrix_eq_zero_of_definite_signature {n p : ℕ} (hp : p = 0 ∨ n ≤ p)
    {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A + signatureMatrix n p * A * signatureMatrix n p = 0) : A = 0 := by
  ext i j
  apply entry_eq_zero_of_same_signature hA
  rcases hp with rfl | hp
  · simp
  · have hi := i.isLt
    have hj := j.isLt
    omega

private theorem eq_real_smul_of_singleton_support {n : ℕ} {s : Fin n}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B) (hAne : A ≠ 0)
    (hAss : A s s = 0) (hBss : B s s = 0)
    (hAz : ∀ i j, i ≠ s → j ≠ s → A i j = 0) (hBz : ∀ i j, i ≠ s → j ≠ s → B i j = 0) :
    ∃ r : ℝ, B = r • A := by
  have hcol : ∃ j, j ≠ s ∧ A j s ≠ 0 := by
    by_contra h
    push Not at h
    apply hAne
    ext i j
    by_cases hi : i = s
    · subst i
      by_cases hj : j = s
      · subst j
        exact hAss
      · rw [← hA.apply s j, h j hj, star_zero]
        rfl
    · by_cases hj : j = s
      · subst j
        exact h i hi
      · exact hAz i j hi hj
  obtain ⟨j, hj, hjA⟩ := hcol
  have hjAstar : star (A j s) ≠ 0 := star_ne_zero.mpr hjA
  have entry (i : Fin n) (hi : i ≠ s) :
      A i s * star (B j s) = B i s * star (A j s) := by
    have prod {M N : Matrix (Fin n) (Fin n) ℂ} (hM : ∀ l, l ≠ s → M i l = 0) :
        (M * N) i j = M i s * N s j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single s]
      · intro l _ hl
        rw [hM l hl, zero_mul]
      · simp
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hAB.eq
    simpa only [prod (fun l hl => hAz i l hi hl), prod (fun l hl => hBz i l hi hl),
      hB.apply s j, hA.apply s j] using he
  let c := star (B j s) / star (A j s)
  have hc : c * star (A j s) = star (B j s) := div_mul_cancel₀ _ hjAstar
  have col (i : Fin n) (hi : i ≠ s) : B i s = c * A i s := by
    apply mul_right_cancel₀ hjAstar
    rw [← entry i hi, ← hc, ← mul_assoc, mul_comm (A i s) c]
  have hcstar : star c = c := by
    have h := congrArg star (col j hj)
    rw [star_mul, ← hc] at h
    exact (mul_right_cancel₀ hjAstar (h.trans (mul_comm _ _))).symm
  have hreal : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp hcstar
  refine ⟨c.re, ?_⟩
  ext i l
  simp only [Matrix.smul_apply, Complex.real_smul, hreal]
  by_cases hi : i = s
  · subst i
    by_cases hl : l = s
    · subst l
      rw [hAss, hBss, mul_zero]
    · rw [← hB.apply s l, col l hl, star_mul, hcstar, hA.apply s l, mul_comm]
  · by_cases hl : l = s
    · subst l
      exact col i hi
    · rw [hAz i l hi hl, hBz i l hi hl, mul_zero]

/-- A commuting real subspace of Hermitian matrices anticommuting with a signature matrix
has dimension at most one if one of the signature indices is at most one. -/
theorem finrank_le_one_of_commuting_signature {n p : ℕ} (hp : p ≤ 1 ∨ n ≤ p + 1)
    (S : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hS : ∀ A ∈ S, A.IsHermitian ∧ A + signatureMatrix n p * A * signatureMatrix n p = 0)
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, Commute A B) : Module.finrank ℝ S ≤ 1 := by
  apply finrank_le_one_iff.mpr
  by_cases hdef : p = 0 ∨ n ≤ p
  · refine ⟨0, fun B => ⟨0, Subtype.ext ?_⟩⟩
    simpa using (matrix_eq_zero_of_definite_signature hdef (hS _ B.2).2).symm
  have hpn : p < n := by omega
  have hs : ∃ s : Fin n, ∀ i j : Fin n, i ≠ s → j ≠ s → (i.val < p ↔ j.val < p) := by
    rcases hp with hp | hp
    · let s : Fin n := ⟨0, by omega⟩
      refine ⟨s, fun i j hi hj => ?_⟩
      have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      omega
    · let s : Fin n := ⟨p, hpn⟩
      refine ⟨s, fun i j hi hj => ?_⟩
      have hi' : i.val ≠ p := fun h => hi (Fin.ext h)
      have hj' : j.val ≠ p := fun h => hj (Fin.ext h)
      have hiLt := i.isLt
      have hjLt := j.isLt
      omega
  obtain ⟨s, hs⟩ := hs
  by_cases hne : ∃ A : S, (A : Matrix (Fin n) (Fin n) ℂ) ≠ 0
  · obtain ⟨A, hAne⟩ := hne
    refine ⟨A, fun B => ?_⟩
    obtain ⟨hA, hAσ⟩ := hS A A.2
    obtain ⟨hB, hBσ⟩ := hS B B.2
    obtain ⟨r, hr⟩ := eq_real_smul_of_singleton_support hA hB (hcomm A A.2 B B.2) hAne
      (entry_eq_zero_of_same_signature hAσ (i := s) (j := s) Iff.rfl)
      (entry_eq_zero_of_same_signature hBσ Iff.rfl)
      (fun i j hi hj => entry_eq_zero_of_same_signature hAσ (hs i j hi hj))
      (fun i j hi hj => entry_eq_zero_of_same_signature hBσ (hs i j hi hj))
    exact ⟨r, Subtype.ext hr.symm⟩
  · push Not at hne
    refine ⟨0, fun B => ⟨0, Subtype.ext ?_⟩⟩
    simpa using (hne B).symm

end Langlands.RealReductive
