import Langlands.Endoscopy.Weighted.FilteredPole
import Langlands.Endoscopy.Weighted.FilteredInverseProof
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Roots

/-! # Proof of the pole order on one filtered radical -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified.RankOne

namespace FilteredPole

open Polynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- The point at which the uniform inverse polynomial is evaluated for the
matrix `A(t)` and the target `w`. -/
def invPoint (A : Matrix (Fin n) (Fin n) F[X]) (t : F) (w : Fin n → F) :
    FilteredInverse.Var n → F :=
  Sum.elim (Sum.elim (Function.uncurry (A.map (Polynomial.eval t)))
    (fun _ => (1 - A.map (Polynomial.eval t)).det⁻¹)) w

theorem eval_det (A : Matrix (Fin n) (Fin n) F[X]) (t : F) :
    ((1 - A).det).eval t = (1 - A.map (Polynomial.eval t)).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | h <;> simp [*]

theorem eval₂_map_C (D : F[X]) (t : F) (w : Fin n → F) :
    (D.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)).eval₂ (MvPolynomial.eval w) t =
      D.eval t := by
  rw [Polynomial.eval₂_map]
  have : (MvPolynomial.eval w).comp (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) =
      RingHom.id F := by
    ext a; simp
  rw [this]
  rfl

/-- A polynomial in the inverse data becomes, after multiplication by a power
of `det (1 - A(t))`, a polynomial in `t` with coefficients polynomial in the
target coordinates, wherever the determinant is invertible. -/
theorem exists_numerator (A : Matrix (Fin n) (Fin n) F[X])
    (G : MvPolynomial (FilteredInverse.Var n) F) :
    ∃ (N : ℕ) (R : Polynomial (MvPolynomial (Fin n) F)), ∀ t w,
      (1 - A.map (Polynomial.eval t)).det ≠ 0 →
      R.eval₂ (MvPolynomial.eval w) t =
        (1 - A.map (Polynomial.eval t)).det ^ N * MvPolynomial.eval (invPoint A t w) G := by
  set D : Polynomial (MvPolynomial (Fin n) F) := ((1 - A).det).map MvPolynomial.C with hD
  have hDe : ∀ t w, D.eval₂ (MvPolynomial.eval w) t = (1 - A.map (Polynomial.eval t)).det := by
    intro t w
    rw [hD, eval₂_map_C, eval_det]
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, Polynomial.C (MvPolynomial.C a), fun t w _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N₁, R₁, h₁⟩ := hp
    obtain ⟨N₂, R₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, R₁ * D ^ N₂ + R₂ * D ^ N₁, fun t w ht => ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_pow, h₁ t w ht, h₂ t w ht, hDe, map_add]
    ring
  | mul_X p v hp =>
    obtain ⟨N, R, h⟩ := hp
    rcases v with (⟨a, b⟩ | u) | j
    · refine ⟨N, R * (A a b).map MvPolynomial.C, fun t w ht => ?_⟩
      rw [Polynomial.eval₂_mul, h t w ht, map_mul, MvPolynomial.eval_X, eval₂_map_C]
      simp only [invPoint, Sum.elim_inl]
      rw [mul_assoc]
      rfl
    · refine ⟨N + 1, R, fun t w ht => ?_⟩
      rw [h t w ht, map_mul, MvPolynomial.eval_X]
      simp only [invPoint, Sum.elim_inl, Sum.elim_inr]
      field_simp
      ring
    · refine ⟨N, R * Polynomial.C (MvPolynomial.X j), fun t w ht => ?_⟩
      rw [Polynomial.eval₂_mul, h t w ht, map_mul, MvPolynomial.eval_X, Polynomial.eval₂_C,
        MvPolynomial.eval_X]
      simp only [invPoint, Sum.elim_inr]
      ring

/-- Two polynomials agreeing away from the roots of a nonzero polynomial are
equal over an infinite field. -/
theorem eq_of_eval_eq_of_ne_zero [Infinite F] {D : F[X]} (hD : D ≠ 0) {a b : F[X]}
    (h : ∀ t, D.eval t ≠ 0 → a.eval t = b.eval t) : a = b := by
  apply Polynomial.eq_of_infinite_eval_eq
  exact Set.Infinite.mono (fun t ht => h t ht)
    (Polynomial.finite_setOfPred_isRoot hD).infinite_compl

/-- The displacement at a fixed vector as a polynomial in the parameter. -/
def dispPoly (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F) (A : Matrix (Fin n) (Fin n) F[X])
    (x : Fin n → F) (i : Fin n) : F[X] :=
  MvPolynomial.eval₂ Polynomial.C
    (Sum.elim (-(A.mulVec (fun k => Polynomial.C (x k)))) (fun k => Polynomial.C (x k))) (p i)

theorem eval_dispPoly (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F)
    (A : Matrix (Fin n) (Fin n) F[X]) (x : Fin n → F) (i : Fin n) (t : F) :
    (dispPoly p A x i).eval t = displacement p A t x i := by
  rw [dispPoly, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id F := by
    ext a; simp
  have hg : (⇑(Polynomial.evalRingHom t) ∘ Sum.elim (-(A.mulVec fun k => Polynomial.C (x k)))
      fun k => Polynomial.C (x k)) = Sum.elim (-((A.map (Polynomial.eval t)).mulVec x)) x := by
    funext v
    rcases v with i | i
    · simp [Matrix.mulVec, dotProduct, Polynomial.eval_finsetSum]
    · simp
  rw [hC, MvPolynomial.eval₂_id, hg]
  rfl

/-- Substitution of the displacement at a fixed vector. -/
def subst (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F) (A : Matrix (Fin n) (Fin n) F[X])
    (x : Fin n → F) (R : Polynomial (MvPolynomial (Fin n) F)) : F[X] :=
  R.eval₂ (MvPolynomial.eval₂Hom Polynomial.C (dispPoly p A x)) Polynomial.X

theorem eval_subst (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F)
    (A : Matrix (Fin n) (Fin n) F[X]) (x : Fin n → F) (R : Polynomial (MvPolynomial (Fin n) F))
    (t : F) :
    (subst p A x R).eval t = R.eval₂ (MvPolynomial.eval (displacement p A t x)) t := by
  rw [subst, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp [eval_dispPoly]
  · simp

theorem subst_mul (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F)
    (A : Matrix (Fin n) (Fin n) F[X]) (x : Fin n → F) (R S : Polynomial (MvPolynomial (Fin n) F)) :
    subst p A x (R * S) = subst p A x R * subst p A x S :=
  Polynomial.eval₂_mul _ _

theorem subst_X_pow (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F)
    (A : Matrix (Fin n) (Fin n) F[X]) (x : Fin n → F) (e : ℕ) :
    subst p A x (Polynomial.X ^ e) = Polynomial.X ^ e :=
  Polynomial.eval₂_X_pow _ _

/-- At the origin the displacement does not depend on the parameter, so the
substitution is the coefficientwise evaluation at the fixed point `Δ_0(0)`. -/
theorem subst_zero [Infinite F] (p : Fin n → MvPolynomial (Fin n ⊕ Fin n) F)
    (A : Matrix (Fin n) (Fin n) F[X]) (R : Polynomial (MvPolynomial (Fin n) F)) :
    subst p A 0 R = R.map (MvPolynomial.eval (displacement p A 0 0)) := by
  have hconst : ∀ i, dispPoly p A 0 i = Polynomial.C (displacement p A 0 0 i) := by
    intro i
    apply Polynomial.funext
    intro t
    rw [eval_dispPoly, Polynomial.eval_C]
    simp [displacement]
  have hψ : MvPolynomial.eval₂Hom Polynomial.C (dispPoly p A 0) =
      Polynomial.C.comp (MvPolynomial.eval (displacement p A 0 0)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp [hconst]
  rw [subst, hψ]
  rfl

end FilteredPole

open FilteredPole Polynomial

universe t

/-- The pole order statement follows from the uniform polynomial inverse. -/
theorem filteredPole_of_filteredInverse (hinv : FilteredInverseStatement.{t}) :
    FilteredPoleStatement.{t} := by
  intro F _ _ n d p A ⟨t₀, ht₀⟩ hfilt κ _ f ⟨j₀, hj₀⟩
  obtain ⟨q, hq⟩ := hinv F n d p
  set y : F → (Fin n → F) → Fin n → F :=
    fun t w i => MvPolynomial.eval (invPoint A t w) (q i) with hy
  have hinvt : ∀ t : F, (1 - A.map (Polynomial.eval t)).det ≠ 0 →
      (∀ x, y t (displacement p A t x) = x) ∧ (∀ w, displacement p A t (y t w) = w) := by
    intro t ht
    obtain ⟨W, hW0, hWd, hWa, hWL, hWΔ⟩ := hfilt t ht
    exact hq (A.map (Polynomial.eval t)) ht W hW0 hWd hWa hWL hWΔ
  set D : F[X] := (1 - A).det with hD
  have hDe : ∀ t, D.eval t = (1 - A.map (Polynomial.eval t)).det := fun t => eval_det A t
  have hD0 : D ≠ 0 := by
    intro h
    apply ht₀
    rw [← hDe, h, Polynomial.eval_zero]
  -- uniqueness: two pole orders agree
  have key : ∀ k₁ k₂, Pole (displacement p A) (fun x j => MvPolynomial.eval x (f j)) k₁ →
      Pole (displacement p A) (fun x j => MvPolynomial.eval x (f j)) k₂ → k₂ ≤ k₁ := by
    rintro k₁ k₂ ⟨u₁, P₁, hu₁, -, hP₁⟩ ⟨u₂, P₂, hu₂, ⟨-, -, j, hj⟩, hP₂⟩
    rw [Nat.sub_self] at hj
    obtain ⟨z, hz⟩ : ∃ z, MvPolynomial.eval z ((P₂ j).coeff 0) ≠ 0 := by
      by_contra! hcon
      exact hj (MvPolynomial.funext fun z => by simpa using hcon z)
    have hpoly : Polynomial.X ^ k₂ * u₂ * (P₁ j).map (MvPolynomial.eval z) =
        Polynomial.X ^ k₁ * (u₁ * (P₂ j).map (MvPolynomial.eval z)) := by
      apply eq_of_eval_eq_of_ne_zero hD0
      intro t ht
      obtain ⟨-, hright⟩ := hinvt t (by rwa [← hDe])
      have e₁ : (P₁ j).eval₂ (MvPolynomial.eval z) t =
          t ^ k₁ * u₁.eval t * MvPolynomial.eval (y t z) (f j) := by
        have := hP₁ t (y t z) j
        rwa [hright z] at this
      have e₂ : (P₂ j).eval₂ (MvPolynomial.eval z) t =
          t ^ k₂ * u₂.eval t * MvPolynomial.eval (y t z) (f j) := by
        have := hP₂ t (y t z) j
        rwa [hright z] at this
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map,
        e₁, e₂]
      ring
    by_contra! hlt
    have hdvd : Polynomial.X ^ (k₁ + 1) ∣
        Polynomial.X ^ k₁ * (u₁ * (P₂ j).map (MvPolynomial.eval z)) := by
      rw [← hpoly]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow _ (Nat.succ_le_of_lt hlt)) _) _
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.X_dvd_iff,
      Polynomial.mul_coeff_zero, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero] at hdvd
    exact mul_ne_zero hu₁ hz hdvd
  -- existence: numerators with a common power of the determinant
  have hnum : ∀ j, ∃ (N : ℕ) (R : Polynomial (MvPolynomial (Fin n) F)), ∀ t w,
      (1 - A.map (Polynomial.eval t)).det ≠ 0 →
      R.eval₂ (MvPolynomial.eval w) t =
        (1 - A.map (Polynomial.eval t)).det ^ N * MvPolynomial.eval (y t w) (f j) := by
    intro j
    obtain ⟨N, R, hR⟩ := exists_numerator A (MvPolynomial.bind₁ q (f j))
    refine ⟨N, R, fun t w ht => ?_⟩
    rw [hR t w ht]
    congr 1
    exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id F) (invPoint A t w) q (f j)
  choose N R hR using hnum
  set M : ℕ := Finset.univ.sup N with hM
  set R' : κ → Polynomial (MvPolynomial (Fin n) F) :=
    fun j => R j * (D.map MvPolynomial.C) ^ (M - N j) with hR'def
  have hR' : ∀ j t w, D.eval t ≠ 0 →
      (R' j).eval₂ (MvPolynomial.eval w) t = D.eval t ^ M * MvPolynomial.eval (y t w) (f j) := by
    intro j t w ht
    have hle : N j ≤ M := Finset.le_sup (Finset.mem_univ j)
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
    rw [hR'def]
    simp only
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, eval₂_map_C, hR j t w (by rwa [← hDe]),
      ← hDe, hc, Nat.add_sub_cancel_left]
    ring
  -- the identity of polynomials in the parameter at each fixed vector
  have hId : ∀ j x, subst p A x (R' j) = D ^ M * Polynomial.C (MvPolynomial.eval x (f j)) := by
    intro j x
    apply eq_of_eval_eq_of_ne_zero hD0
    intro t ht
    rw [eval_subst, hR' j t _ ht, (hinvt t (by rwa [← hDe])).1 x]
    simp [Polynomial.eval_pow]
  -- split off the power of the parameter in the determinant
  obtain ⟨u₀, hDu, hu₀X⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD0 0
  generalize D.rootMultiplicity 0 = m at hDu
  simp only [map_zero, sub_zero] at hDu hu₀X
  have hu₀ : u₀.eval 0 ≠ 0 := by
    rwa [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at hu₀X
  have hRHS : ∀ c : F, D ^ M * Polynomial.C c =
      Polynomial.X ^ (m * M) * (u₀ ^ M * Polynomial.C c) := by
    intro c
    rw [hDu, mul_pow, ← pow_mul]
    ring
  -- The coefficient of t^(m*M) in R' j₀ is nonzero because f j₀ is nonzero at the origin.
  have hcoeff : (R' j₀).coeff (m * M) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun P => P.coeff (m * M)) (hId j₀ 0)
    simp only [subst_zero, Polynomial.coeff_map, h0, map_zero, hRHS,
      Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at h1
    rw [Polynomial.coeff_zero_eq_eval_zero] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at h1
    exact mul_ne_zero (pow_ne_zero _ hu₀) hj₀ h1.symm
  -- the least order of the numerators
  set e : ℕ := sInf {i | ∃ j, (R' j).coeff i ≠ 0} with he
  have hmem : m * M ∈ {i | ∃ j, (R' j).coeff i ≠ 0} := ⟨j₀, hcoeff⟩
  have he_le : e ≤ m * M := Nat.sInf_le hmem
  obtain ⟨j₁, hj₁⟩ : ∃ j, (R' j).coeff e ≠ 0 := Nat.sInf_mem ⟨_, hmem⟩
  have hlow : ∀ j, ∀ i < e, (R' j).coeff i = 0 := by
    intro j i hi
    by_contra hc
    exact Nat.notMem_of_lt_sInf hi ⟨j, hc⟩
  choose S hS using fun j => Polynomial.X_pow_dvd_iff.mpr (hlow j)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he_le
  have hpole : Pole (displacement p A) (fun x j => MvPolynomial.eval x (f j)) k := by
    unfold Pole Order
    refine ⟨u₀ ^ M, S, ?_, ⟨le_rfl, ?_, j₁, ?_⟩, ?_⟩
    · rw [Polynomial.eval_pow]
      exact pow_ne_zero _ hu₀
    · intro j i hi
      simp at hi
    · simpa [hS j₁, Polynomial.coeff_X_pow_mul'] using hj₁
    · intro t x j
      have h1 := hId j x
      rw [hS j, subst_mul, subst_X_pow, hRHS, hk, pow_add, mul_assoc] at h1
      have h2 := mul_left_cancel₀ (pow_ne_zero e Polynomial.X_ne_zero) h1
      rw [← eval_subst, h2]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      ring
  exact ⟨k, hpole, fun k' hk' => le_antisymm (key _ _ hpole hk') (key _ _ hk' hpole)⟩

/-- The pole order on one filtered radical exists and is unique. -/
theorem filteredPole : FilteredPoleStatement.{t} :=
  filteredPole_of_filteredInverse filteredInverse

end Langlands.Endoscopy.Weighted.Unramified.RankOne
