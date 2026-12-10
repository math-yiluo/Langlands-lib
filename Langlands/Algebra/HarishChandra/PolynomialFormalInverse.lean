import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Formal inversion of polynomial coordinates
-/

namespace Langlands.Algebra.HarishChandra

open PowerSeries

variable {R : Type*} [CommRing R] {ι : Type*}

private theorem coeff_eval₂_congr {n : ℕ} (p : MvPolynomial ι R)
    {a b : ι → PowerSeries R} (h : ∀ i m, m ≤ n → coeff m (a i) = coeff m (b i)) :
    coeff n (p.eval₂ C a) = coeff n (p.eval₂ C b) := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C r => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp h, hq h]
  | mul_X p i hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_X, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro m hm
      have he := Finset.mem_antidiagonal.mp hm
      rw [hp (fun j d hd => h j d (by omega)), h i m.2 (by omega)]

private theorem coeff_zero_eval₂ (p : MvPolynomial ι R)
    {a : ι → PowerSeries R} (ha : ∀ i, coeff 0 (a i) = 0) :
    coeff 0 (p.eval₂ C a) = p.coeff 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, MvPolynomial.eval₂_comp_left,
    constantCoeff_comp_C]
  have he : (⇑(constantCoeff (R := R)) ∘ a) = fun _ => 0 :=
    funext fun i => (coeff_zero_eq_constantCoeff_apply (a i)).symm.trans (ha i)
  rw [he, MvPolynomial.eval₂_zero'_apply]
  rfl

private theorem coeff_eval₂_sub [Fintype ι] {n : ℕ} (hn : 0 < n) (p : MvPolynomial ι R)
    {a b : ι → PowerSeries R} (ha : ∀ i, coeff 0 (a i) = 0)
    (h : ∀ i m, m < n → coeff m (a i) = coeff m (b i)) :
    coeff n (p.eval₂ C a) - coeff n (p.eval₂ C b) =
      ∑ i, p.coeff (Finsupp.single i 1) * (coeff n (a i) - coeff n (b i)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp [MvPolynomial.coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero)]
  | add p q hp hq =>
      simp only [MvPolynomial.eval₂_add, map_add, AddMonoidAlgebra.coeff_add]
      change _ = ∑ i, (p.coeff (Finsupp.single i 1) + q.coeff (Finsupp.single i 1)) *
        (coeff n (a i) - coeff n (b i))
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, ← hp, ← hq]
      abel
  | mul_X p i _ =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_X, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single (0, n), Finset.sum_eq_single i]
      · rw [← zero_add (Finsupp.single i 1), MvPolynomial.coeff_mul_X,
          coeff_zero_eval₂ p ha, coeff_zero_eval₂ p (fun j => (h j 0 hn).symm.trans (ha j)),
          mul_sub]
      · intro j _ hj
        simp [MvPolynomial.coeff_mul_X', Ne.symm hj]
      · simp
      · intro ⟨r, s⟩ hm hne
        simp only [Finset.mem_antidiagonal] at hm
        have hs : s < n := by
          by_contra! hsn
          exact hne (Prod.ext (by omega) (by omega))
        rw [h i s hs]
        by_cases hr : r < n
        · rw [coeff_eval₂_congr p (fun j m hm => h j m (by omega)), sub_self]
        · have hs0 : s = 0 := by omega
          simp [hs0, ← h i 0 hn, ha i]
      · simp

/-- Polynomial coordinates with invertible linear part can be inverted on
formal arcs based at their constant term. -/
theorem existsUnique_eval₂_powerSeries_eq [Fintype ι] (p : ι → MvPolynomial ι R)
    (linearPart : (ι → R) ≃ₗ[R] (ι → R))
    (hlinear : ∀ x j, linearPart x j = ∑ i, (p j).coeff (Finsupp.single i 1) * x i)
    (y : ι → PowerSeries R) (hy : ∀ j, coeff 0 (y j) = (p j).coeff 0) :
    ∃! a : ι → PowerSeries R, (∀ i, coeff 0 (a i) = 0) ∧
      ∀ j, (p j).eval₂ C a = y j := by
  let step : ℕ → ι → PowerSeries R := Nat.rec 0 fun n previous =>
    let delta := linearPart.symm fun j => coeff (n + 1) (y j) -
      coeff (n + 1) ((p j).eval₂ C previous)
    fun i => previous i + monomial (n + 1) (delta i)
  have hstep (n m : ℕ) (i : ι) (hm : m < n + 1) :
      coeff m (step (n + 1) i) = coeff m (step n i) := by
    change coeff m (step n i + monomial (n + 1) _) = _
    simp [coeff_monomial, ne_of_lt hm]
  have hstable (m n : ℕ) (i : ι) (hm : m ≤ n) :
      coeff m (step n i) = coeff m (step m i) := by
    induction n with
    | zero => obtain rfl : m = 0 := by omega
              rfl
    | succ n ih =>
        rcases hm.eq_or_lt with he | hl
        · rw [he]
        · exact (hstep n m i hl).trans (ih (by omega))
  have hzero (n : ℕ) (i : ι) : coeff 0 (step n i) = 0 := by
    rw [hstable 0 n i (Nat.zero_le _)]
    exact map_zero _
  let a (i : ι) : PowerSeries R := mk fun m => coeff m (step m i)
  have hprefix (m n : ℕ) (i : ι) (hm : m ≤ n) :
      coeff m (a i) = coeff m (step n i) :=
    (coeff_mk _ _).trans (hstable m n i hm).symm
  have ha (i : ι) : coeff 0 (a i) = 0 :=
    (hprefix 0 0 i le_rfl).trans (hzero 0 i)
  have hsolution (j : ι) : (p j).eval₂ C a = y j := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => exact (coeff_zero_eval₂ (p j) ha).trans (hy j).symm
    | succ n =>
        rw [coeff_eval₂_congr (p j) (fun i m hm => hprefix m (n + 1) i hm)]
        have h := coeff_eval₂_sub (Nat.succ_pos n) (p j) (hzero (n + 1))
          (fun i m hm => hstep n m i hm)
        rw [← hlinear] at h
        have hdelta (i : ι) :
            coeff (n + 1) (step (n + 1) i) - coeff (n + 1) (step n i) =
              (linearPart.symm fun j => coeff (n + 1) (y j) -
                coeff (n + 1) ((p j).eval₂ C (step n))) i := by
          change coeff (n + 1) (step n i + monomial (n + 1) _) - _ = _
          rw [map_add, coeff_monomial_same, add_sub_cancel_left]
        simp only [hdelta, linearPart.apply_symm_apply] at h
        exact sub_left_inj.mp h
  refine ⟨a, ⟨ha, hsolution⟩, ?_⟩
  rintro b ⟨hb, hbsol⟩
  suffices h : ∀ n i, coeff n (b i) = coeff n (a i) from
    funext fun i => PowerSeries.ext fun n => h n i
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => intro i; rw [hb i, ha i]
      | succ n =>
          have h : linearPart (fun i => coeff (n + 1) (b i) - coeff (n + 1) (a i)) = 0 := by
            funext j
            rw [hlinear, ← coeff_eval₂_sub (Nat.succ_pos n) (p j) hb
              (fun i m hm => ih m hm i), hbsol, hsolution, sub_self]
            rfl
          have h' := linearPart.injective (h.trans (map_zero linearPart).symm)
          intro i
          exact sub_eq_zero.mp (congrFun h' i)

end Langlands.Algebra.HarishChandra
