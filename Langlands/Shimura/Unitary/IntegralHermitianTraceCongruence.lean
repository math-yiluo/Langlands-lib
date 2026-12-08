import Langlands.Shimura.Unitary.IntegralHermitianCongruence

/-! # Integral Hermitian congruence using a unit trace -/

open Matrix

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.UnitTrace

variable {R : Type*} [CommRing R] [StarRing R]

private theorem isUnit_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι R} (h : IsUnit H) : IsUnit Hᴴ := isUnit_star.mpr h

private theorem congruence_comp {ι : Type*} [Fintype ι]
    (H P Q : Matrix ι ι R) : (P * Q)ᴴ * H * (P * Q) = Qᴴ * (Pᴴ * H * P) * Q := by
  simp only [conjTranspose_mul, mul_assoc]

private theorem isHermitian_congruence {ι : Type*} [Fintype ι]
    {H : Matrix ι ι R} (hH : Hᴴ = H) (P : Matrix ι ι R) : (Pᴴ * H * P)ᴴ = Pᴴ * H * P := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hH, mul_assoc]

/-- A unimodular Hermitian matrix over a local ring with an element of unit
trace has a unit diagonal entry after an invertible congruence. -/
private theorem exists_unit_diagonal [IsLocalRing R] {n : ℕ}
    (htrace : ∃ b : R, IsUnit (b + star b))
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hH : Hᴴ = H) (hU : IsUnit H) :
    ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) R, IsUnit P ∧ ∃ i, IsUnit ((Pᴴ * H * P) i i) := by
  classical
  by_cases hd : ∃ i, IsUnit (H i i)
  · exact ⟨1, isUnit_one, by simpa using hd⟩
  push Not at hd
  obtain ⟨U, rfl⟩ := hU
  let i : Fin (n + 1) := 0
  have hu : IsUnit (∑ j, (U : Matrix _ _ R) i j *
      (↑U⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) j i) := by
    rw [← mul_apply, Units.mul_inv, one_apply_eq]
    exact isUnit_one
  obtain ⟨j, _, hj⟩ := IsLocalRing.exists_of_isUnit_sum hu
  obtain ⟨a, ha⟩ := (IsUnit.mul_iff.mp hj).1
  have hji : j ≠ i := fun e => hd i (e ▸ (IsUnit.mul_iff.mp hj).1)
  obtain ⟨b, hb⟩ := htrace
  let t : R := (↑a⁻¹ : R) * b
  let X := single j i t
  have hX : X * X = 0 := single_mul_single_of_ne t j i j hji.symm t
  have hP : IsUnit (1 + X) := by
    refine ⟨⟨1 + X, 1 - X, ?_, ?_⟩, rfl⟩ <;>
      simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hX] <;> abel
  refine ⟨1 + X, hP, i, ?_⟩
  have he : star ((U : Matrix _ _ R) i j) = (U : Matrix _ _ R) j i :=
    congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R => M j i) hH
  have ht : (U : Matrix _ _ R) i j * t = b := by
    rw [← ha]
    change (a : R) * ((↑a⁻¹ : R) * b) = b
    rw [← mul_assoc, a.mul_inv, one_mul]
  have ht' : star t * (U : Matrix _ _ R) j i = star b := by
    rw [← he, ← star_mul, ht]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := ↑U
  have hentry : ((1 + X)ᴴ * M * (1 + X) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i i =
      (b + star b) + ((U : Matrix _ _ R) i i + star t * (U : Matrix _ _ R) j j * t) := by
    simp only [X, conjTranspose_add, conjTranspose_one, conjTranspose_single, add_mul, mul_add,
      one_mul, mul_one, Matrix.add_apply, single_mul_apply_same, mul_single_apply_same]
    rw [ht, ht']
    ring
  let z := (U : Matrix _ _ R) i i + star t * (U : Matrix _ _ R) j j * t
  have hz : ¬ IsUnit z := IsLocalRing.nonunits_add (hd i)
    (fun h => hd j (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp h).1).2)
  rw [hentry]
  change IsUnit (b + star b + z)
  by_contra hn
  have heq : b + star b + z + -z = b + star b := by ring
  have hnonunit := IsLocalRing.nonunits_add hn (fun h : IsUnit (-z) => hz (by simpa using h.neg))
  exact (heq ▸ hnonunit) hb

private theorem eliminate_first_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (PUnit ⊕ ι) (PUnit ⊕ ι) R) (hH : Hᴴ = H) (hU : IsUnit H)
    (a u : Rˣ) (ha : H (Sum.inl ()) (Sum.inl ()) = a) (hu : star (u : R) * (a : R) * u = 1) :
    ∃ T : Matrix (PUnit ⊕ ι) (PUnit ⊕ ι) R, IsUnit T ∧
      ∃ D : Matrix ι ι R, Dᴴ = D ∧ IsUnit D ∧ Tᴴ * H * T = fromBlocks 1 0 0 D := by
  let A := scalar PUnit (a : R)
  let B := H.toBlocks₁₂
  let U := scalar PUnit (u : R)
  let V := scalar PUnit (↑a⁻¹ : R)
  let N := -(V * B)
  let T := fromBlocks U N (0 : Matrix ι PUnit R) (1 : Matrix ι ι R)
  have hT : IsUnit T := isUnit_fromBlocks_zero₂₁.mpr
    ⟨u.isUnit.map (scalar PUnit), isUnit_one⟩
  have hA : H.toBlocks₁₁ = A := by
    ext ⟨⟩ ⟨⟩
    simpa [A, toBlocks₁₁, scalar_apply] using ha
  have hdiag : Uᴴ * A * U = 1 := by
    ext ⟨⟩ ⟨⟩
    simpa [A, U, scalar_apply, mul_apply] using hu
  have hAV : A * V = 1 := by simp [A, V]
  have hzero : A * N + B = 0 := by simp [N, ← Matrix.mul_assoc, hAV]
  have hHT : H * T = fromBlocks (A * U) 0 (H.toBlocks₂₁ * U) (H.toBlocks₂₁ * N + H.toBlocks₂₂) := by
    change A * N + H.toBlocks₁₂ = 0 at hzero
    conv_lhs => rw [← H.fromBlocks_toBlocks, hA]
    simp only [T, fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.mul_one, hzero]
  let D := H.toBlocks₂₁ * N + H.toBlocks₂₂
  let C := Nᴴ * (A * U) + H.toBlocks₂₁ * U
  have hstep : Tᴴ * H * T = fromBlocks 1 0 C D := by
    rw [Matrix.mul_assoc, hHT]
    simp only [T, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add,
      ← Matrix.mul_assoc, hdiag, C, D]
  have hs := isHermitian_congruence hH T
  rw [hstep, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero] at hs
  obtain ⟨_, _, hc, hd⟩ := fromBlocks_inj.mp hs
  have hblock : IsUnit (fromBlocks (1 : Matrix PUnit PUnit R) 0 C D) :=
    hstep ▸ ((isUnit_conjTranspose hT).mul hU).mul hT
  refine ⟨T, hT, D, hd, (isUnit_fromBlocks_zero₁₂.mp hblock).2, ?_⟩
  rw [hstep, ← hc]

/-- A unimodular Hermitian matrix over a local ring with an element of unit
trace and surjective norms on invariant units is integrally congruent to
the identity. -/
theorem exists_integral_orthonormal_basis_of_unit_trace [IsLocalRing R]
    (htrace : ∃ b : R, IsUnit (b + star b))
    (hnorm : ∀ a : Rˣ, star (a : R) = a → ∃ u : Rˣ, star (u : R) * (a : R) * u = 1)
    {n : ℕ} (H : Matrix (Fin n) (Fin n) R) (hH : Hᴴ = H) (hU : IsUnit H) :
    ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧ Pᴴ * H * P = 1 := by
  induction n with
  | zero => exact ⟨1, isUnit_one, Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨P, hP, i, a, ha⟩ := exists_unit_diagonal htrace H hH hU
    let H₁ := Pᴴ * H * P
    have h₁ := isHermitian_congruence hH P
    let e : Fin (n + 1) ≃ PUnit ⊕ Fin n :=
      (finSuccEquiv' i).trans ((Equiv.optionEquivSumPUnit (Fin n)).trans (Equiv.sumComm _ _))
    let f := reindexAlgEquiv R R e
    have hstar (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : (f Z)ᴴ = f Zᴴ := rfl
    have he : e.symm (Sum.inl ()) = i := finSuccEquiv'_symm_none i
    have ha' : f H₁ (Sum.inl ()) (Sum.inl ()) = a := by
      change H₁ (e.symm (Sum.inl ())) (e.symm (Sum.inl ())) = a
      rw [he]
      exact ha.symm
    have has : star (a : R) = a := by
      have h := congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) R => X i i) h₁
      change star (H₁ i i) = H₁ i i at h
      change (a : R) = H₁ i i at ha
      rwa [← ha] at h
    obtain ⟨u, hu⟩ := hnorm a has
    have hH₁ : IsUnit H₁ := ((isUnit_conjTranspose hP).mul hU).mul hP
    obtain ⟨T, hT, D, hD, hDU, hcong⟩ := eliminate_first_block (f H₁) (by rw [hstar, h₁])
      (hH₁.map f.toRingEquiv) a u ha' hu
    obtain ⟨Q, hQ, hq⟩ := ih D hD hDU
    let S := fromBlocks (1 : Matrix PUnit PUnit R) 0 0 Q
    have hS : IsUnit S := isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, hQ⟩
    have hs : Sᴴ * fromBlocks (1 : Matrix PUnit PUnit R) 0 0 D * S = 1 := by
      simpa only [S, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
        fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
        add_zero, zero_add, hq] using (fromBlocks_one (α := R) (l := PUnit) (m := Fin n))
    refine ⟨P * f.symm (T * S), hP.mul ((hT.mul hS).map f.symm.toRingEquiv), ?_⟩
    rw [congruence_comp]
    apply f.injective
    rw [map_mul, map_mul, ← hstar, AlgEquiv.apply_symm_apply, congruence_comp, hcong, hs, map_one]

/-- An integral orthonormal basis change for the same hypotheses. -/
def integralOrthonormalBasis [IsLocalRing R]
    (htrace : ∃ b : R, IsUnit (b + star b))
    (hnorm : ∀ a : Rˣ, star (a : R) = a → ∃ u : Rˣ, star (u : R) * (a : R) * u = 1)
    {n : ℕ} (H : Matrix (Fin n) (Fin n) R) (hH : Hᴴ = H) (hU : IsUnit H) :
    { P : Matrix (Fin n) (Fin n) R // IsUnit P ∧ Pᴴ * H * P = 1 } :=
  Classical.indefiniteDescription _ (exists_integral_orthonormal_basis_of_unit_trace htrace hnorm H hH hU)

end Langlands.Shimura.KottwitzUnramified.UnitTrace
