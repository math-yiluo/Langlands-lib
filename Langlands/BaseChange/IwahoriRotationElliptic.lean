import Langlands.BaseChange.CompositionParahoric
import Langlands.JacquetLanglands.RegularElliptic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Ellipticity of the full Iwahori rotation coset -/

noncomputable section

open Matrix Polynomial ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

private def integralRotation (π : 𝒪[F]) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝒪[F] :=
  diagonal (fun i => if i = Fin.last m then π else 1) * (finRotate (m + 1)).permMatrix 𝒪[F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem integralRotation_map :
    (integralRotation π m).map 𝒪[F].subtype =
      (iwahoriRotation hπ m : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
  have hperm :
      ((finRotate (m + 1)).permMatrix 𝒪[F]).map 𝒪[F].subtype =
        (finRotate (m + 1)).permMatrix F := by
    ext i j
    simp only [Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    split_ifs <;> simp
  rw [integralRotation, Matrix.map_mul, diagonal_map (map_zero 𝒪[F].subtype), hperm]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hact : (iwahoriRotation hπ m).val *ᵥ v = rotationEquiv hπ m v := by
    change (Matrix.mulVecLin (iwahoriRotation hπ m).val) v = _
    rw [← Matrix.GeneralLinearGroup.coe_toLin (iwahoriRotation hπ m),
      toLin_iwahoriRotation, rotationUnit_apply]
  simp only [Matrix.toLin'_apply, hact, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  funext i
  rw [Matrix.mulVec_diagonal, rotationEquiv_apply]
  change ((if i = Fin.last m then π else 1 : 𝒪[F]) : F) * v (finRotate _ i) =
    rotationWeight m π i * v (finRotate _ i)
  by_cases hi : i = Fin.last m <;> simp [rotationWeight, hi]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem integralRotation_mul_apply (J : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝒪[F])
    (i j : Fin (m + 1)) :
    (integralRotation π m * J) i j =
      (if i = Fin.last m then π else 1) * J (finRotate (m + 1) i) j := by
  rw [integralRotation, mul_assoc, Matrix.diagonal_mul]
  rw [show (finRotate (m + 1)).permMatrix 𝒪[F] * J = J.submatrix (finRotate (m + 1)) id
    from PEquiv.toMatrix_toPEquiv_mul _ _]
  simp only [Matrix.submatrix_apply, id_eq]

/-- In characteristic zero, the coset of the basic rotation by the standard
Iwahori subgroup is regular elliptic. Its integral characteristic polynomial
is Eisenstein at the uniformizer. -/
def IwahoriRotationEllipticStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (π : 𝒪[F]) (hπ : Irreducible π)
    (m : ℕ) (g : GL (Fin (m + 1)) F),
    g ∈ J0 F (blkOf (BlockShape.singletons (m + 1))) →
    ∃ A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝒪[F],
      A.map 𝒪[F].subtype = ((iwahoriRotation hπ m * g : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
      A.charpoly.IsEisensteinAt (IsLocalRing.maximalIdeal 𝒪[F]) ∧
      JacquetLanglands.IsRegularElliptic (iwahoriRotation hπ m * g)

/-- The residue of the rotated matrix is strictly upper triangular, and the
determinant has exactly one factor of the uniformizer. -/
theorem iwahoriRotationElliptic : IwahoriRotationEllipticStatement.{u} := by
  intro F _ _ _ _ _ π hπ m g hg
  let g₀ : Kint F m := ⟨g, J0_le_Kint _ hg⟩
  let J := (IntegralReduction.integralEquiv 𝒪[F] m).symm g₀
  let A := integralRotation π m * J.val
  let res := IsLocalRing.residue 𝒪[F]
  have hJ : J.val.map 𝒪[F].subtype = g.val := by
    ext i j
    exact IntegralReduction.integralEquiv_symm_apply_val 𝒪[F] m g₀ i j
  have hA : A.map 𝒪[F].subtype = (iwahoriRotation hπ m * g).val := by
    change (integralRotation π m * J.val).map 𝒪[F].subtype = _
    rw [Matrix.map_mul, integralRotation_map hπ, hJ, Units.val_mul]
  have hred : (J.val.map res).IsUpperTriangular :=
    (BlockShape.singletons_mem_parabolic_iff 𝓀[F] (red F m g₀)).mp
      ((red_mem_parabolic_iff (B := BlockShape.singletons (m + 1)) g₀).mpr hg)
  have hπres : res π = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hstrict {i j : Fin (m + 1)} (hji : j ≤ i) : (A.map res) i j = 0 := by
    change res ((integralRotation π m * J.val) i j) = 0
    rw [integralRotation_mul_apply, map_mul]
    by_cases hi : i = Fin.last m
    · rw [ite_eq_left hi, hπres, zero_mul]
    · have hlt : j < finRotate (m + 1) i := hji.trans_lt ((lt_finRotate_iff_ne_last i).mpr hi)
      have hzero : res (J.val (finRotate (m + 1) i) j) = 0 := hred hlt
      rw [hzero, mul_zero]
  have htri : (A.map res).IsUpperTriangular := by
    intro i j hij
    exact hstrict hij.le
  have hchar : (A.charpoly.map res) = X ^ (m + 1) := by
    rw [← Matrix.charpoly_map, Matrix.charpoly_of_isUpperTriangular _ htri]
    simp only [hstrict le_rfl, C_0, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet : ∃ a : 𝒪[F], IsUnit a ∧ A.det = π * a := by
    let s := Equiv.Perm.sign (finRotate (m + 1))
    have hs : IsUnit (((s : ℤ) : 𝒪[F])) := s.isUnit.map (Int.castRingHom 𝒪[F])
    have hJdet : IsUnit J.val.det := (Matrix.GeneralLinearGroup.det J).isUnit
    refine ⟨((s : ℤ) : 𝒪[F]) * J.val.det, hs.mul hJdet, ?_⟩
    change (integralRotation π m * J.val).det = _
    rw [integralRotation, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_permutation, Fintype.prod_ite_eq', mul_assoc]
  let I := IsLocalRing.maximalIdeal 𝒪[F]
  have hI := IsLocalRing.maximalIdeal.isMaximal 𝒪[F]
  have hEisenstein : A.charpoly.IsEisensteinAt I := by
    apply (Matrix.charpoly_monic A).isEisensteinAt_of_mem_of_notMem hI.ne_top
    · intro k hk
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hk
      rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, hchar,
        Polynomial.coeff_X_pow, ite_eq_right hk.ne]
    · intro h
      have hdetmem : A.det ∈ I ^ 2 := by
        rw [Matrix.det_eq_sign_charpoly_coeff]
        exact (I ^ 2).mul_mem_left _ h
      obtain ⟨a, ha, hπa⟩ := hdet
      rw [hπa] at hdetmem
      change π * a ∈ (IsLocalRing.maximalIdeal 𝒪[F]) ^ 2 at hdetmem
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        pow_two, mul_dvd_mul_iff_left hπ.ne_zero] at hdetmem
      exact hπ.not_isUnit (isUnit_of_dvd_unit hdetmem ha)
  have hirrO : Irreducible A.charpoly := hEisenstein.irreducible hI.isPrime
    (Matrix.charpoly_monic A).isPrimitive (by simp)
  have hirr : Irreducible (iwahoriRotation hπ m * g).val.charpoly := by
    rw [← hA, Matrix.charpoly_map]
    exact (A.charpoly_monic.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hirrO
  exact ⟨A, hA, hEisenstein, hirr.separable, hirr⟩

end Langlands.BaseChange
