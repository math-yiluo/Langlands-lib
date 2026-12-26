import Langlands.Endoscopy.Weighted.GradedLaw
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots

/-! # Proof of the filtration of a positively graded polynomial law -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified.RankOne

universe t

section MixedTerms

variable {F : Type t} [Field F] {σ : Type*}

/-- If every argument lies in `I`, the value moves from the value at `0` by an
element of `I`. -/
private theorem aeval_sub_aeval_zero_mem {R : Type*} [CommRing R] [Algebra F R]
    (I : Ideal R) (α : σ → R) (hα : ∀ k, α k ∈ I) (P : MvPolynomial σ F) :
    MvPolynomial.aeval α P - MvPolynomial.aeval 0 P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simpa only [map_add, add_sub_add_comm] using I.add_mem hp hq
  | mul_X p k _ =>
    simpa only [map_mul, MvPolynomial.aeval_X, Pi.zero_apply, mul_zero, sub_zero] using
      I.mul_mem_left (MvPolynomial.aeval α p) (hα k)

/-- The second difference of a polynomial in arguments from `I` and from `J`
lies in `I * J`. -/
private theorem mixed_mem {R : Type*} [CommRing R] [Algebra F R]
    (I J : Ideal R) (α β : σ → R) (hα : ∀ k, α k ∈ I) (hβ : ∀ k, β k ∈ J)
    (P : MvPolynomial σ F) :
    MvPolynomial.aeval (α + β) P - MvPolynomial.aeval α P - MvPolynomial.aeval β P
      + MvPolynomial.aeval 0 P ∈ I * J := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    convert (I * J).add_mem hp hq using 1
    simp only [map_add]
    ring
  | mul_X p k hp =>
    have h₁ := Ideal.mul_mem_mul (aeval_sub_aeval_zero_mem I α hα p) (hβ k)
    have h₂ := Ideal.mul_mem_mul (hα k) (aeval_sub_aeval_zero_mem J β hβ p)
    convert (I * J).add_mem ((I * J).add_mem ((I * J).mul_mem_right ((α + β) k) hp) h₁) h₂
      using 1
    simp only [map_mul, MvPolynomial.aeval_X, Pi.add_apply, Pi.zero_apply]
    ring

/-- Evaluating the substitution into `F[X]` at a point of `F`. -/
private theorem eval_aeval (z : F) (α : σ → Polynomial F) (P : MvPolynomial σ F) :
    Polynomial.eval z (MvPolynomial.aeval α P) =
      MvPolynomial.eval (fun k => Polynomial.eval z (α k)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

/-- Over an infinite field, the scaling identity holds after substituting
`u_k X^{ω k}` into the polynomial. -/
private theorem lift [Infinite F] (ω : σ → ℕ) (d : ℕ) (P : MvPolynomial σ F)
    (hP : ∀ (z : F) (u : σ → F),
      MvPolynomial.eval (fun k => z ^ ω k * u k) P = z ^ d * MvPolynomial.eval u P)
    (u : σ → F) :
    MvPolynomial.aeval (fun k => Polynomial.C (u k) * Polynomial.X ^ ω k) P =
      Polynomial.C (MvPolynomial.eval u P) * Polynomial.X ^ d := by
  apply Polynomial.funext
  intro z
  rw [eval_aeval]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have e : (fun k => u k * z ^ ω k) = fun k => z ^ ω k * u k :=
    funext fun k => mul_comm _ _
  rw [e, hP z u, mul_comm]

/-- A graded polynomial of degree `d` has no mixed terms in arguments of
weights at least `a` and at least `b` when `d < a + b`. -/
private theorem no_mixed [Infinite F] (ω : σ → ℕ) (d : ℕ) (P : MvPolynomial σ F)
    (hP : ∀ (z : F) (u : σ → F),
      MvPolynomial.eval (fun k => z ^ ω k * u k) P = z ^ d * MvPolynomial.eval u P)
    {a b : ℕ} (hd : d < a + b) (u v : σ → F)
    (hu : ∀ k, u k ≠ 0 → a ≤ ω k) (hv : ∀ k, v k ≠ 0 → b ≤ ω k) :
    MvPolynomial.eval (u + v) P - MvPolynomial.eval u P - MvPolynomial.eval v P
      + MvPolynomial.eval 0 P = 0 := by
  have mem : ∀ (u : σ → F) (a : ℕ), (∀ k, u k ≠ 0 → a ≤ ω k) → ∀ k,
      Polynomial.C (u k) * Polynomial.X ^ ω k ∈
        Ideal.span {(Polynomial.X : Polynomial F) ^ a} := by
    intro u a hu k
    rw [Ideal.mem_span_singleton]
    by_cases h : u k = 0
    · simp [h]
    · exact Dvd.dvd.mul_left (pow_dvd_pow _ (hu k h)) _
  have h := mixed_mem _ _ (fun k => Polynomial.C (u k) * Polynomial.X ^ ω k)
    (fun k => Polynomial.C (v k) * Polynomial.X ^ ω k) (mem u a hu) (mem v b hv) P
  rw [Ideal.span_singleton_mul_span_singleton, ← pow_add, Ideal.mem_span_singleton] at h
  have hadd : ((fun k => Polynomial.C (u k) * Polynomial.X ^ ω k) +
      fun k => Polynomial.C (v k) * Polynomial.X ^ ω k) =
      fun k => Polynomial.C ((u + v) k) * Polynomial.X ^ ω k := by
    funext k
    simp [add_mul]
  have hzero : (0 : σ → Polynomial F) =
      fun k => Polynomial.C ((0 : σ → F) k) * Polynomial.X ^ ω k := by
    funext k
    simp
  rw [hadd, hzero, lift ω d P hP (u + v), lift ω d P hP u, lift ω d P hP v,
    lift ω d P hP 0] at h
  have hc := (Polynomial.X_pow_dvd_iff.mp h) d hd
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
    ite_true] at hc
  exact hc

end MixedTerms

variable {F : Type t} [Field F] {n : ℕ}

/-- Vectors vanishing on every coordinate of weight at most `i`. -/
private def level (w : Fin n → ℕ) (i : ℕ) : Submodule F (Fin n → F) where
  carrier := {v | ∀ j, w j ≤ i → v j = 0}
  add_mem' := by
    intro a b ha hb j hj
    simp [ha j hj, hb j hj]
  zero_mem' := by
    intro j _
    rfl
  smul_mem' := by
    intro c v hv j hj
    simp [hv j hj]

private theorem mem_level {w : Fin n → ℕ} {i : ℕ} {v : Fin n → F} :
    v ∈ level w i ↔ ∀ j, w j ≤ i → v j = 0 :=
  Iff.rfl

/-- Commutation with all dilations forbids entries between distinct weights. -/
private theorem weight_eq_of_entry [Infinite F] (D : GradedLaw F n) {k l : Fin n}
    (h : D.L k l ≠ 0) : D.w k = D.w l := by
  classical
  have key : ∀ z : F, z ^ D.w l * D.L k l = z ^ D.w k * D.L k l := by
    intro z
    have hc := congrFun (D.commute z (Pi.single l 1)) k
    have hd : dilate D.w z (Pi.single l (1 : F)) = Pi.single l (z ^ D.w l) := by
      funext j
      by_cases hj : j = l
      · subst hj
        simp [dilate]
      · simp [dilate, hj]
    rw [hd] at hc
    simpa [dilate, Matrix.mulVec_single, mul_comm] using hc
  have hpoly : (Polynomial.X : Polynomial F) ^ D.w l = Polynomial.X ^ D.w k := by
    apply Polynomial.funext
    intro z
    simpa using (mul_left_inj' h).mp (key z)
  have hdeg := congrArg Polynomial.natDegree hpoly
  simp only [Polynomial.natDegree_X_pow] at hdeg
  exact hdeg.symm

/-- MW II.1.5: one filtration for the law and for every displacement. -/
theorem gradedLaw : GradedLawStatement.{t} := by
  intro F _ _ n D
  classical
  have hA : ∀ (t : F) x,
      (D.A.map (Polynomial.eval t)).mulVec x = dilate D.w (1 + t) (D.L.mulVec x) := by
    intro t x
    funext i
    simp [GradedLaw.A, Matrix.mulVec, dotProduct, dilate, Finset.mul_sum, mul_assoc]
  have hgr : ∀ j (z : F) (u : Fin n ⊕ Fin n → F),
      MvPolynomial.eval (fun k => z ^ Sum.elim D.w D.w k * u k) (D.p j) =
        z ^ D.w j * MvPolynomial.eval u (D.p j) := by
    intro j z u
    have h := D.graded z (u ∘ Sum.inl) (u ∘ Sum.inr) j
    rw [Sum.elim_comp_inl_inr] at h
    have e : (fun k => z ^ Sum.elim D.w D.w k * u k) =
        Sum.elim (dilate D.w z (u ∘ Sum.inl)) (dilate D.w z (u ∘ Sum.inr)) := by
      funext k
      cases k <;> rfl
    rw [e]
    exact h
  have hzero : ∀ j, MvPolynomial.eval 0 (D.p j) = 0 := by
    intro j
    have h := D.left 0 j
    rw [Sum.elim_zero_zero] at h
    exact h
  have hmul : ∀ i x y s r, s ∈ level D.w i → r ∈ level D.w i →
      D.mul (x + s) (y + r) - D.mul x y - (s + r) ∈ level D.w (i + 1) := by
    intro i x y s r hs hr
    rw [mem_level] at hs hr ⊢
    intro j hj
    have high : ∀ (v : Fin n → F) k, (∀ j, D.w j ≤ i → v j = 0) → v k ≠ 0 →
        i + 1 ≤ D.w k := by
      intro v k hv hk
      by_contra hlt
      exact hk (hv k (by omega))
    have h₁ := no_mixed (Sum.elim D.w D.w) (D.w j) (D.p j) (hgr j)
      (a := 1) (b := i + 1) (by omega) (Sum.elim x y) (Sum.elim s r)
      (by
        intro k _
        cases k with
        | inl k => exact D.pos k
        | inr k => exact D.pos k)
      (by
        intro k hk
        cases k with
        | inl k => exact high s k hs hk
        | inr k => exact high r k hr hk)
    have h₂ := no_mixed (Sum.elim D.w D.w) (D.w j) (D.p j) (hgr j)
      (a := i + 1) (b := i + 1) (by omega) (Sum.elim s 0) (Sum.elim 0 r)
      (by
        intro k hk
        cases k with
        | inl k => exact high s k hs hk
        | inr k => exact (hk rfl).elim)
      (by
        intro k hk
        cases k with
        | inl k => exact (hk rfl).elim
        | inr k => exact high r k hr hk)
    have e₁ : Sum.elim x y + Sum.elim s r = Sum.elim (x + s) (y + r) := by
      funext k
      cases k <;> rfl
    have e₂ : Sum.elim s (0 : Fin n → F) + Sum.elim (0 : Fin n → F) r = Sum.elim s r := by
      funext k
      cases k <;> simp
    rw [e₁] at h₁
    rw [e₂, D.right s j, D.left r j] at h₂
    have h₀ := hzero j
    simp only [Pi.sub_apply, Pi.add_apply, GradedLaw.mul]
    linear_combination h₁ + h₂ - 2 * h₀
  refine ⟨hA, ⟨-1, ?_⟩, Finset.univ.sup D.w, level D.w, ?_, ?_, ?_, hmul, ?_⟩
  · have h : D.A.map (Polynomial.eval (-1 : F)) = 0 := by
      ext i j
      simp [GradedLaw.A, zero_pow (D.pos i).ne']
    rw [h, sub_zero, Matrix.det_one]
    exact one_ne_zero
  · ext v
    simp only [Submodule.mem_top, iff_true, mem_level]
    intro j hj
    have := D.pos j
    omega
  · ext v
    simp only [Submodule.mem_bot, mem_level]
    constructor
    · intro hv
      funext j
      exact hv j (Finset.le_sup (Finset.mem_univ j))
    · rintro rfl j _
      rfl
  · intro i i' hii' v hv
    rw [mem_level] at hv ⊢
    intro j hj
    exact hv j (hj.trans hii')
  · intro t B
    have hL : ∀ i, ∀ s ∈ level D.w i, D.L.mulVec s ∈ level D.w i := by
      intro i s hs
      rw [mem_level] at hs ⊢
      intro j hj
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro l _
      by_cases h : D.L j l = 0
      · simp [h]
      · rw [hs l (by rw [← weight_eq_of_entry D h]; exact hj), mul_zero]
    have hAs : ∀ i, ∀ s ∈ level D.w i,
        (D.A.map (Polynomial.eval t)).mulVec s ∈ level D.w i := by
      intro i s hs
      have h := hL i s hs
      rw [mem_level] at h ⊢
      intro j hj
      rw [hA, dilate, h j hj, mul_zero]
    have hB : ∀ s, B.mulVec s = -(D.A.map (Polynomial.eval t)).mulVec s + s := by
      intro s
      simp only [B, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    refine ⟨fun i s hs => ?_, fun i x s hs => ?_⟩
    · rw [hB]
      exact add_mem (neg_mem (hAs i s hs)) hs
    · have h := hmul i (-(D.A.map (Polynomial.eval t)).mulVec x) x
        (-(D.A.map (Polynomial.eval t)).mulVec s) s (neg_mem (hAs i s hs)) hs
      have e₁ : D.Δ t (x + s) = D.mul (-(D.A.map (Polynomial.eval t)).mulVec x +
          -(D.A.map (Polynomial.eval t)).mulVec s) (x + s) := by
        rw [← neg_add, ← Matrix.mulVec_add]
        rfl
      have e₂ : D.Δ t x = D.mul (-(D.A.map (Polynomial.eval t)).mulVec x) x := rfl
      rw [e₁, e₂, hB]
      exact h

end Langlands.Endoscopy.Weighted.Unramified.RankOne
