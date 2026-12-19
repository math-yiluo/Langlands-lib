import Langlands.Endoscopy.Weighted.GoodPrime
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Localization

/-! # Only finitely many primes fail Waldspurger's condition at a given rank

The proof bounds every test of `RootPrimeTests` by minors of size at most `N`
whose entries are root-coroot pairings, hence lie in `[-4, 4]`. -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Endoscopy.Weighted

open Matrix

/-- The root-coroot pairings of a finite root datum have absolute value at most `4`. -/
theorem abs_pairing_le_four {m n : ℕ} (R : RootDatum (Fin m) (Fin n → ℤ) (Fin n → ℤ))
    (i j : Fin m) : |R.pairing i j| ≤ 4 := by
  have h := R.pairingIn_pairingIn_mem_set_of_isCrystallographic i j
  have he : R.pairingIn ℤ i j = R.pairing i j := by
    simpa using R.algebraMap_pairingIn ℤ i j
  rw [← he]
  generalize R.pairingIn ℤ i j = x at h
  generalize R.pairingIn ℤ j i = y at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h.1]; norm_num)

/-- Linearly independent rows contain a nonsingular square minor: some choice of columns
gives linearly independent columns of a square matrix. -/
private theorem exists_linearIndependent_minor {κ : Type*} [Fintype κ] {m : ℕ}
    (v : κ → Fin m → ℚ) (hv : LinearIndependent ℚ v) :
    ∃ e : κ → Fin m, LinearIndependent ℚ (fun t : κ => fun s : κ => v s (e t)) := by
  classical
  let V : Matrix κ (Fin m) ℚ := Matrix.of v
  have hrow : LinearIndependent ℚ V.row := hv
  have hrank : V.rank = Fintype.card κ := hrow.rank_matrix
  have hcols : Submodule.span ℚ (Set.range V.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← V.rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card]
  obtain ⟨τ, f, hf, hspan, hli⟩ := exists_linearIndependent' ℚ V.col
  have : Finite τ := Finite.of_injective f hf
  have : Fintype τ := Fintype.ofFinite τ
  let B : Module.Basis τ ℚ (κ → ℚ) := Module.Basis.mk hli (by rw [hspan, hcols])
  have hcard : Fintype.card τ = Fintype.card κ := by
    have := Module.finrank_eq_card_basis B
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  let eq : κ ≃ τ := Fintype.equivOfCardEq hcard.symm
  exact ⟨f ∘ eq, hli.comp eq eq.injective⟩

/-- The bound `N! * 4 ^ N` for the determinants of square integral matrices of size at
most `N` with entries in `[-4, 4]`. -/
def minorBound (N : ℕ) : ℕ := N.factorial * 4 ^ N

theorem minorBound_mono {a N : ℕ} (h : a ≤ N) : minorBound a ≤ minorBound N :=
  Nat.mul_le_mul (Nat.factorial_le h) (Nat.pow_le_pow_right (by norm_num) h)

private theorem abs_det_le_minorBound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℤ) (hB : ∀ i j, |B i j| ≤ 4) :
    |B.det| ≤ minorBound (Fintype.card κ) := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := B) (x := 4) hB
  simp only [AbsoluteValue.abs_apply, nsmul_eq_mul] at this
  simpa [minorBound] using this

private theorem abs_adjugate_le_minorBound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℤ) (hB : ∀ i j, |B i j| ≤ 4) (s t : κ) :
    |B.adjugate s t| ≤ minorBound (Fintype.card κ) := by
  rw [adjugate_apply]
  apply abs_det_le_minorBound
  intro i k
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> norm_num
  · exact hB i k

/-- Cramer's rule for a linearly independent family of at most `N` integral vectors with
entries in `[-4, 4]`: there is a nonzero integer `D` with `|D| ≤ N! * 4 ^ N` such that
`D` times every coefficient of a combination with integral values is an integer, bounded
when the values lie in `[-4, 4]`. -/
private theorem cramer_core {κ : Type*} [Fintype κ] [DecidableEq κ] {m N : ℕ}
    (hκ : Fintype.card κ ≤ N) (w : κ → Fin m → ℤ) (hw : ∀ t j, |w t j| ≤ 4)
    (hli : LinearIndependent ℚ (fun t j => (w t j : ℚ))) :
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ minorBound N ∧
      ∀ (c : κ → ℚ) (x : Fin m → ℤ), (∀ j, ∑ u, c u * (w u j : ℚ) = x j) →
        ∀ t, ∃ y : ℤ, (D : ℚ) * c t = y ∧
          ((∀ j, |x j| ≤ 4) → |y| ≤ N * minorBound N * 4) := by
  obtain ⟨e, he⟩ := exists_linearIndependent_minor _ hli
  let B : Matrix κ κ ℤ := Matrix.of fun s t => w s (e t)
  have hBb : ∀ s t, |B s t| ≤ 4 := fun s t => hw _ _
  have hdet : B.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hx0
    have key := Fintype.linearIndependent_iff.mp he (fun t => (x t : ℚ)) (by
      funext s
      have hs := congrArg (Int.cast : ℤ → ℚ) (congrFun hx s)
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.zero_apply] at hs
      push_cast at hs
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hs]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _)
    funext t
    exact_mod_cast key t
  let Bq : Matrix κ κ ℚ := (Int.castRingHom ℚ).mapMatrix B
  have hcr : ∀ c : κ → ℚ, ∀ t,
      (B.det : ℚ) * c t = ∑ s, (c ᵥ* Bq) s * (B.adjugate s t : ℚ) := by
    intro c t
    have h1 : c ᵥ* Bq ᵥ* Bq.adjugate = Bq.det • c := by
      rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
    have h2 := congrFun h1 t
    rw [Pi.smul_apply, smul_eq_mul] at h2
    have hdq : Bq.det = (B.det : ℚ) := (RingHom.map_det _ _).symm
    have haq : Bq.adjugate = (Int.castRingHom ℚ).mapMatrix B.adjugate :=
      (RingHom.map_adjugate _ _).symm
    rw [← hdq, ← h2, vecMul, dotProduct, haq]
    rfl
  refine ⟨B.det, hdet, (abs_det_le_minorBound B hBb).trans (by exact_mod_cast minorBound_mono hκ),
    fun c x hx t => ⟨∑ s, x (e s) * B.adjugate s t, ?_, fun hx4 => ?_⟩⟩
  · rw [hcr c t]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hx (e s)]
    simp [Bq, vecMul, dotProduct, B]
  · calc |∑ s, x (e s) * B.adjugate s t|
        ≤ ∑ s, |x (e s) * B.adjugate s t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : κ, (4 * minorBound N : ℤ) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hx4 _)
            ((abs_adjugate_le_minorBound B hBb s t).trans (by exact_mod_cast minorBound_mono hκ))
            (abs_nonneg _) (by norm_num)
      _ = Fintype.card κ * (4 * minorBound N) := by simp
      _ ≤ N * minorBound N * 4 := by
          have : (Fintype.card κ : ℤ) ≤ N := by exact_mod_cast hκ
          nlinarith [(by positivity : (0 : ℤ) ≤ minorBound N)]

section RootDatum

variable {m n : ℕ} (R : RootDatum (Fin m) (Fin n → ℤ) (Fin n → ℤ))

/-- The values of a character on all coroots, as a `ℤ`-linear map to rational vectors. -/
private def corootEval : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℚ) :=
  (Algebra.linearMap ℤ ℚ).compLeft (Fin m) ∘ₗ
    LinearMap.pi (fun j => R.toLinearMap.flip (R.coroot j))

private theorem corootEval_root (i : Fin m) : corootEval R (R.root i) = corootValues R i := by
  funext j
  simp [corootEval, corootValues, RootPairing.root_coroot_eq_pairing]

/-- A family of roots with linearly independent coroot values has at most `n` members. -/
theorem card_le_of_linearIndependent_corootValues {κ : Type*} [Fintype κ] (i : κ → Fin m)
    (h : LinearIndependent ℚ (corootValues R ∘ i)) : Fintype.card κ ≤ n := by
  have h1 : LinearIndependent ℤ (corootValues R ∘ i) := h.restrict_scalars' ℤ
  have h2 : corootValues R ∘ i = corootEval R ∘ (R.root ∘ i) := by
    funext t
    exact (corootEval_root R (i t)).symm
  rw [h2] at h1
  simpa using (LinearIndependent.of_comp _ h1).fintype_card_le_finrank

/-- Linearly independent roots have linearly independent coroot values, because the
root form is anisotropic on the span of the roots. -/
theorem linearIndependent_corootValues {κ : Type*} [Fintype κ] (i : κ → Fin m)
    (h : LinearIndependent ℤ (R.root ∘ i)) : LinearIndependent ℚ (corootValues R ∘ i) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  apply h g
  have hy : ∀ j, R.toLinearMap (∑ t, g t • R.root (i t)) (R.coroot j) = 0 := by
    intro j
    have := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, Pi.zero_apply] at this
    simp only [corootValues, zsmul_eq_mul] at this
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_zsmul, LinearMap.smul_apply, RootPairing.root_coroot_eq_pairing, smul_eq_mul]
    exact_mod_cast this
  apply R.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero
  · exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i t, rfl⟩)
  · rw [RootPairing.rootForm_apply_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : R.coroot' j (∑ t, g t • (R.root ∘ i) t) = 0 := by
      show R.toLinearMap.flip (R.coroot j) _ = 0
      rw [LinearMap.flip_apply]
      exact hy j
    rw [this, mul_zero]

/-- In rank at most `N`, the height of a root with respect to any base is bounded by
`N * (N * (N! * 4 ^ N) * 4)` in absolute value. -/
theorem abs_height_le {N : ℕ} (hn : n ≤ N) (b : R.Base) (i : Fin m) :
    |b.height i| ≤ N * (N * minorBound N * 4) := by
  classical
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  rw [RootPairing.Base.height_eq_sum hf]
  have hind : LinearIndependent ℤ (R.root ∘ ((↑) : b.support → Fin m)) :=
    b.linearIndepOn_root.linearIndependent
  have hcard : Fintype.card b.support ≤ N := by
    have := hind.fintype_card_le_finrank
    rw [Module.finrank_fin_fun] at this
    exact this.trans hn
  obtain ⟨D, hD0, -, hD⟩ := cramer_core hcard (fun k j => R.pairing k j)
    (fun k j => abs_pairing_le_four R k j) (linearIndependent_corootValues R _ hind)
  have hsum : ∀ j, ∑ u : b.support, (f u : ℚ) * (R.pairing u j : ℚ) = R.pairing i j := by
    intro j
    have := congrArg (fun x => R.toLinearMap x (R.coroot j)) hf
    simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
      RootPairing.root_coroot_eq_pairing, smul_eq_mul] at this
    rw [this, ← Finset.sum_coe_sort b.support]
    push_cast
    rfl
  have hfb : ∀ k : b.support, |f k| ≤ N * minorBound N * 4 := by
    intro k
    obtain ⟨y, hy, hyb⟩ := hD (fun u => (f u : ℚ)) (fun j => R.pairing i j) hsum k
    have hyb := hyb (fun j => abs_pairing_le_four R i j)
    have hDy : D * f k = y := by exact_mod_cast hy
    calc |f k| ≤ |D| * |f k| := le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hD0)
      _ = |y| := by rw [← abs_mul, hDy]
      _ ≤ _ := hyb
  calc |∑ j ∈ b.support, f j| ≤ ∑ j ∈ b.support, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : b.support, |f k| := (Finset.sum_coe_sort _ _).symm
    _ ≤ ∑ _k : b.support, (N * minorBound N * 4 : ℤ) := Finset.sum_le_sum fun k _ => hfb k
    _ = Fintype.card b.support * (N * minorBound N * 4 : ℤ) := by simp
    _ ≤ N * (N * minorBound N * 4) := by
        have : (Fintype.card b.support : ℤ) ≤ N := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right this (by positivity)

/-- The Coxeter bound of any base in rank at most `N` is bounded in terms of `N` alone. -/
theorem coxeterBound_le {N : ℕ} (hn : n ≤ N) (b : R.Base) :
    Ngo.coxeterBound b ≤ N * (N * minorBound N * 4) + 1 := by
  unfold Ngo.coxeterBound
  apply Finset.sup_le
  intro i _
  have h := (abs_le.mp (abs_height_le R hn b i)).2
  rw [Int.toNat_le]
  push_cast
  linarith

end RootDatum

private theorem not_dvd_of_abs_lt {p : ℕ} {D : ℤ} (hD : D ≠ 0) (h : |D| < p) :
    ¬ (p : ℤ) ∣ D := by
  intro hdvd
  have := Int.le_of_dvd (abs_pos.mpr hD) ((dvd_abs _ _).mpr hdvd)
  linarith

private theorem den_dvd_of_mul_eq {D y : ℤ} {q : ℚ} (hD : D ≠ 0) (h : (D : ℚ) * q = y) :
    (q.den : ℤ) ∣ D := by
  have hq : q = (y : ℚ) / D := by
    rw [eq_div_iff (by exact_mod_cast hD)]
    linarith
  rw [hq, ← Rat.divInt_eq_div]
  exact Rat.den_dvd y D

private theorem num_dvd_of_mul_eq {D y : ℤ} {q : ℚ} (hD : D ≠ 0) (h : (D : ℚ) * q = y) :
    q.num ∣ y := by
  have hq : q = (y : ℚ) / D := by
    rw [eq_div_iff (by exact_mod_cast hD)]
    linarith
  rw [hq, ← Rat.divInt_eq_div]
  exact Rat.num_dvd y hD

/-- An explicit threshold depending only on `N`: every prime above it satisfies
`WaldspurgerGood N`. -/
def eventualBound (N : ℕ) : ℕ :=
  N + 1 + minorBound N + 3 * (N * (N * minorBound N * 4))

/-- Every root datum of rank at most `N` passes the tests of `RootPrimeTests` at any
`p > eventualBound N`. -/
theorem rootPrimeTests_of_lt {N p m n : ℕ} (hn : n ≤ N) (hp : eventualBound N < p)
    (R : RootDatum (Fin m) (Fin n → ℤ) (Fin n → ℤ)) : RootPrimeTests p R := by
  have hpz : ((eventualBound N : ℕ) : ℤ) < p := by exact_mod_cast hp
  simp only [eventualBound] at hpz
  push_cast at hpz
  have hmb : (0 : ℤ) ≤ minorBound N := by positivity
  have hN : (0 : ℤ) ≤ N := by positivity
  refine ⟨fun a i hli c => ?_, fun _ b => ?_⟩
  · have ha : Fintype.card (Fin a) ≤ N :=
      (card_le_of_linearIndependent_corootValues R i hli).trans hn
    obtain ⟨D, hD0, hDb, hD⟩ := cramer_core ha (fun t j => R.pairing (i t) j)
      (fun t j => abs_pairing_le_four R _ _) hli
    have hDp : |D| < p := by
      have : (0 : ℤ) ≤ N * (N * minorBound N * 4) := by positivity
      linarith
    refine ⟨fun hint t hpt => ?_, fun ⟨j, hj⟩ => ?_⟩
    · choose x hx using hint
      obtain ⟨y, hy, -⟩ := hD c x (fun j => hx j) t
      exact not_dvd_of_abs_lt hD0 hDp
        ((Int.natCast_dvd_natCast.mpr hpt).trans (den_dvd_of_mul_eq hD0 hy))
    · have hx : ∀ j', ∑ u, c u * (R.pairing (i u) j' : ℚ) = R.pairing j j' := by
        intro j'
        have := congrFun hj j'
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, corootValues] using this
      choose y hy hyb using fun t => hD c (fun j' => R.pairing j j') hx t
      have hyb' : ∀ t, |y t| ≤ N * minorBound N * 4 :=
        fun t => hyb t (fun j' => abs_pairing_le_four R j j')
      set K : ℤ := D - ∑ t, y t with hK
      have hKq : (D : ℚ) * (1 - ∑ t, c t) = K := by
        rw [hK, mul_sub, mul_one, Finset.mul_sum]
        push_cast
        rw [Finset.sum_congr rfl fun t _ => hy t]
      have hKb : |K| < p := by
        have h1 : |K| ≤ |D| + ∑ t, |y t| :=
          (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        have h2 : ∑ t, |y t| ≤ ∑ _t : Fin a, (N * minorBound N * 4 : ℤ) :=
          Finset.sum_le_sum fun t _ => hyb' t
        have h3 : ∑ _t : Fin a, (N * minorBound N * 4 : ℤ) ≤ N * (N * minorBound N * 4) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : ((Fintype.card (Fin a) : ℕ) : ℤ) ≤ N := by exact_mod_cast ha
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have : (0 : ℤ) ≤ N * (N * minorBound N * 4) := by positivity
        linarith
      by_cases hK0 : K = 0
      · left
        rw [hK0, Int.cast_zero] at hKq
        exact (mul_eq_zero.mp hKq).resolve_left (by exact_mod_cast hD0)
      · right
        refine ⟨fun hpn => ?_, fun hpd => ?_⟩
        · exact not_dvd_of_abs_lt hK0 hKb
            ((Int.natCast_dvd.mpr hpn).trans (num_dvd_of_mul_eq hD0 hKq))
        · exact not_dvd_of_abs_lt hD0 hDp
            ((Int.natCast_dvd_natCast.mpr hpd).trans (den_dvd_of_mul_eq hD0 hKq))
  · have h := coxeterBound_le R hn b
    have hp' : 3 * (N * (N * minorBound N * 4)) < p := by
      have := hp
      unfold eventualBound at this
      omega
    omega

/-- Waldspurger's condition `(P_N)` holds for every prime beyond `eventualBound N`. -/
theorem waldspurgerGoodEventual : WaldspurgerGoodEventualStatement := by
  intro N
  refine ⟨eventualBound N, fun p hp hlt =>
    ⟨hp, ?_, fun m n hn R => rootPrimeTests_of_lt hn hlt R⟩⟩
  unfold eventualBound at hlt
  omega

end Langlands.Endoscopy.Weighted
