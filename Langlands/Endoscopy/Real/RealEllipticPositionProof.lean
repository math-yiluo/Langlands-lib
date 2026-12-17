import Langlands.Endoscopy.Real.RealEllipticPositionStatement

/-! # Monomial action of the split torus normalizer in type D -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticFiltration

namespace EllipticPosition

variable {m : ℕ} {Q : Mat m}

/-- Setting one coordinate to two separates either of its axes from every other axis. -/
private theorem weight_ext {i j : Index m}
    (h : ∀ a : Half m → ℂˣ, torus a i = torus a j) : i = j := by
  let z := Units.mk0 (2 : ℂ) (by norm_num)
  rcases i with i | i <;> rcases j with j | j <;>
    have he := h (fun k => if k = i then z else 1) <;>
    by_cases hij : j = i <;> first | (subst j; rfl) | norm_num [torus, z, hij] at he

/-- A common row for two nonzero entries equates the two column characters. -/
private theorem row_unique (hn : Normalizes Q) {r i j : Index m}
    (hi : Q r i ≠ 0) (hj : Q r j ≠ 0) : i = j := by
  apply weight_ext
  intro a
  obtain ⟨b, hb⟩ := hn a
  have entry (k : Index m) (hk : Q r k ≠ 0) : torus a k = torus b r := by
    have he := congrArg (fun A : Mat m => A r k) hb
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (torus b r)] at he
    exact mul_left_cancel₀ hk he
  exact (entry i hi).trans (entry j hj).symm

private theorem monomial_of_normalizes (ho : EllipticFiltration.Isometry Q) (hn : Normalizes Q) :
    ∃ π : Equiv.Perm (Index m), Monomial π Q := by
  have support (i : Index m) : ∃ k, Q k i ≠ 0 := by
    have h := ho i i.swap
    rw [ite_eq_left rfl] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    exact ⟨k, (mul_ne_zero_iff.mp hk).1⟩
  choose p hp using support
  have hinj : Function.Injective p := by
    intro i j hij
    exact row_unique hn (hp i) (hij.symm ▸ hp j : Q (p i) j ≠ 0)
  let π := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
  refine ⟨π, fun i => Units.mk0 _ (hp i), ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    rfl
  rw [ite_eq_right hij]
  exact by_contra fun h => hij (row_unique hn (hp i) h)

/-- Pairing opposite columns identifies the opposite row and its multiplier. -/
private theorem evenSigned_of_monomial {π : Equiv.Perm (Index m)}
    (ho : EllipticFiltration.Isometry Q) (hd : Q.det = 1) (hq : Monomial π Q) :
    EvenSigned π := by
  obtain ⟨s, hs⟩ := hq
  have paired (i : Index m) : π i.swap = (π i).swap ∧ (s i).val * (s i.swap).val = 1 := by
    have h := ho i i.swap
    rw [ite_eq_left rfl, ← Equiv.sum_comp π] at h
    simp only [hs, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    obtain ⟨j, hj⟩ := π.surjective (π i).swap
    rw [← hj, hs] at h
    by_cases he : j = i.swap
    · subst j
      rw [ite_eq_left rfl] at h
      exact ⟨hj, h⟩
    simp [he] at h
  refine ⟨fun i => (paired i).1, ?_⟩
  have hprod : ∏ i, (s i).val = 1 := by
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => (paired (.inl i)).2
  have hdiag : Q.submatrix π id = Matrix.diagonal (fun i => (s i).val) := by
    ext i j
    exact hs i j
  have h := congrArg Matrix.det hdiag
  rw [Matrix.det_permute, hd, mul_one, Matrix.det_diagonal, hprod] at h
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  simpa using h

end EllipticPosition

open EllipticPosition

/-- A special isometry normalizing the split torus acts by an even signed permutation. -/
theorem realEllipticPosition : RealEllipticPositionStatement := by
  intro m Q ho hd hn
  obtain ⟨π, hq⟩ := monomial_of_normalizes ho hn
  exact ⟨π, evenSigned_of_monomial ho hd hq, hq⟩

end Langlands.Endoscopy.Real
