import Langlands.BaseChange.RegularCentralizer
import Langlands.BaseChange.EllipticConjugationCompactness
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! # The power fiber of an elliptic element with regular power -/

noncomputable section

namespace Langlands.KazhdanPatterson.EllipticStar

open BaseChange JacquetLanglands Matrix _root_.Polynomial

variable {F : Type*} [Field F] {n r : ℕ} [NeZero n]

private theorem torsion_eigenvector (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty)
    (B : GeneralLinear r F) (hB : B ^ n = 1) :
    ∃ (a : rootsOfUnity n F) (v : Fin r → F), v ≠ 0 ∧ B.val *ᵥ v = (a.val : F) • v := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let f := B.val.toLin'
  have hf : f ^ n = 1 := by
    rw [show f = B.val.toLin' from rfl, ← Matrix.toLin'_pow, ← Units.val_pow_eq_pow_val, hB]
    simp [Module.End.one_eq_id]
  obtain ⟨ζ, hζ⟩ := hζ
  have hs := X_pow_sub_one_splits (isPrimitiveRoot_of_mem_primitiveRoots hζ)
  have hd : minpoly F f ∣ X ^ n - C (1 : F) := by
    apply minpoly.dvd
    simp [hf]
  have hm := hs.of_dvd (X_pow_sub_C_ne_zero (NeZero.pos n) _) hd
  obtain ⟨a, ha⟩ := hm.exists_eval_eq_zero
    (minpoly.degree_pos (Algebra.IsIntegral.isIntegral (R := F) f)).ne'
  have hp : a ^ n = 1 := by
    obtain ⟨q, hq⟩ := hd
    have he := congrArg (eval a) hq
    simpa [ha, sub_eq_zero] using he
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [zero_pow (NeZero.ne n)] at hp
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_isRoot.mpr
    (show (minpoly F f).IsRoot a from ha)).exists_hasEigenvector
  exact ⟨⟨Units.mk0 a ha0, Units.ext (by simpa using hp)⟩, v, hv.2, hv.apply_eq_smul⟩

/-- The power fiber consists of scalar root-of-unity translates. -/
theorem eq_scalar_mul_of_pow_eq (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty)
    {x t : GeneralLinear r F} (hx : IsRegularElliptic x)
    (hp : IsRegularSemisimple (x ^ n)) (ht : t ^ n = x ^ n) :
    ∃ a : rootsOfUnity n F, t = GeneralLinear.scalar a.val * x := by
  have hc : Commute t x := by
    have hmem {u : GeneralLinear r F} (hu : u ^ n = x ^ n) : u ∈ glCentralizer (x ^ n) := by
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff, ← hu]
      exact (Commute.refl u).pow_right n |>.eq
    exact congrArg Subtype.val (glCentralizer_mul_comm hp ⟨t, hmem ht⟩ ⟨x, hmem rfl⟩)
  let B := t * x⁻¹
  have hB : B ^ n = 1 := by rw [show B = _ from rfl, hc.inv_right.mul_pow, inv_pow, ht, mul_inv_cancel]
  have hBx : Commute B.val x.val :=
    (hc.mul_left (Commute.refl x).inv_left).map (Units.coeHom _)
  obtain ⟨a, v, hv, hav⟩ := torsion_eigenvector hr hζ B hB
  refine ⟨a, (mul_inv_eq_iff_eq_mul).mp ?_⟩
  apply Units.ext
  change B.val = Matrix.scalar _ (a.val : F)
  apply (isUnit_cyclicBasisMatrix_of_irreducible hx.2 hv).mul_right_cancel
  ext i j
  change (_ : Matrix (Fin r) (Fin r) F).col j i = (_ : Matrix (Fin r) (Fin r) F).col j i
  rw [col_mul_eq_mulVec_col, col_mul_eq_mulVec_col, cyclicBasisMatrix_col, mulVec_mulVec,
    (hBx.pow_right _).eq, ← mulVec_mulVec, hav, mulVec_smul, Matrix.scalar_apply,
    diagonal_const_mulVec]

end Langlands.KazhdanPatterson.EllipticStar
