import Langlands.Algebra.CentralSimple.LandherrNonsplitLocal
import Langlands.Algebra.UnitaryDiscriminant.HermitianBaseChange
import Langlands.GroupScheme.Chevalley.MiddleExteriorDescent

/-! # Signed Gram determinants of a unitary chart with trivial discriminant class -/

noncomputable section

universe u

open Matrix
open scoped TensorProduct

namespace Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle

open Langlands.CentralSimple Langlands.CentralSimple.Landherr Langlands.GroupScheme.SU3Root
open Langlands.UnitaryDiscriminant Langlands.LocalClassField Langlands.GroupScheme.Quaternionic

section QuadraticDet

variable {R : Type*} [Field R] {a : R}

/-- An element of `R(√a)` fixed by the conjugation lies in `R`. -/
theorem eq_algebraMap_re_of_star_eq [CharZero R] {z : QuadraticAlgebra R a 0} (hz : star z = z) :
    z = algebraMap R (QuadraticAlgebra R a 0) z.re := by
  have him : z.im = 0 := by
    have h := congrArg QuadraticAlgebra.im hz
    rw [QuadraticAlgebra.im_star] at h
    have h2 : (2 : R) * z.im = 0 := by linear_combination -h
    simpa using h2
  ext
  · simp
  · simp [him]

/-- In `R(√a)`, the determinant norm of `z` is `z * star z`. -/
theorem algebraMap_algebraNorm_eq_mul_star (z : QuadraticAlgebra R a 0) :
    algebraMap R (QuadraticAlgebra R a 0) (Algebra.norm R z) = z * star z := by
  have h : Algebra.norm R z = QuadraticAlgebra.norm z := by
    rw [Algebra.norm_apply]
    change (DistribSMul.toLinearMap R (QuadraticAlgebra R a 0) z).det = _
    rw [QuadraticAlgebra.det_toLinearMap_eq_norm]
  rw [h, QuadraticAlgebra.algebraMap_norm_eq_mul_star]

end QuadraticDet

variable {K M : Type u} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
  [CharZero K] {F : IntermediateField K M} [Algebra.IsQuadraticExtension K F]
  [Algebra.IsSeparable K F] {m : ℕ} (c : Cocycle F (Fin (2 * (m + 1))))

attribute [local instance] nonsplitAlgebra nonsplit_isScalarTower nonsplit_smulCommClass

/-- **Gram determinants of a chart with trivial discriminant are norms.** Let `c` be a unitary
chart of size `2(m + 1)` whose discriminant class vanishes, and let `F'` be a field of
characteristic zero over `K` in which `d = skewSq K F` is not a square. For every matrix chart
`f` of `F'(√d) ⊗_F B` and invertible Hermitian `H` with `f ∘ τ = H⁻¹ (f ·)^* H`, the signed
determinant `(-1)^(n/2) det H` is a norm from `F'(√d)`. -/
theorem exists_star_mul_eq_det_of_chartDiscriminantClass_eq_zero
    (hzero : c.chartDiscriminantClass = 0)
    (F' : Type u) [Field F'] [Algebra K F'] [CharZero F']
    [Fact (¬ IsSquare (algebraMap K F' (skewSq K F)))] (n : ℕ)
    (f : nonsplitAlg K F c.Alg F' ≃ₐ[nonsplitField K F F']
      Matrix (Fin n) (Fin n) (nonsplitField K F F'))
    (H : (Matrix (Fin n) (Fin n) (nonsplitField K F F'))ˣ)
    (hH : Landherr.ct (nonsplitConjHom K F F') (H : Matrix (Fin n) (Fin n) _) = H)
    (hf : ∀ z, f (nonsplitInvolution K F c.Alg F' c.involution z) =
      (↑H⁻¹ : Matrix (Fin n) (Fin n) _) * Landherr.ct (nonsplitConjHom K F F') (f z) *
        (H : Matrix (Fin n) (Fin n) _)) :
    ∃ b : nonsplitField K F F',
      star b * b = (-1) ^ (n / 2) * (H : Matrix (Fin n) (Fin n) _).det := by
  classical
  have : Algebra.IsQuadraticExtension F' (nonsplitField K F F') := nonsplit_isQuadratic K F F'
  have : Algebra.IsSeparable F' (nonsplitField K F F') := nonsplit_isSeparable K F F'
  have hn : n = 2 * (m + 1) := by
    have h1 := f.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange, c.finrank_alg, Fintype.card_fin, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one] at h1
    exact (Nat.mul_self_inj.mp h1).symm
  subst hn
  have hhalf : 2 * (m + 1) / 2 = m + 1 := by omega
  rw [hhalf]
  set z := (H : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) (nonsplitField K F F')).det
    with hz
  have hzstar : star z = z := by
    have hdet : (Landherr.ct (nonsplitConjHom K F F')
        (H : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) (nonsplitField K F F'))).det =
        star z := by
      rw [hz, Landherr.ct, Matrix.det_transpose, ← nonsplitConjHom_apply, RingHom.map_det]
      rfl
    rw [← hdet]
    exact congrArg Matrix.det hH
  have hzre := eq_algebraMap_re_of_star_eq hzstar
  have hz0 : z ≠ 0 := by
    rw [hz]
    exact (Matrix.isUnit_iff_isUnit_det _).mp H.isUnit |>.ne_zero
  have hre0 : z.re ≠ 0 := by
    intro h0
    apply hz0
    rw [hzre, h0, map_zero]
  let d : F'ˣ := Units.mk0 ((-1) ^ (m + 1) * z.re) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
    one_ne_zero)) hre0)
  have hd : algebraMap F' (nonsplitField K F F') (d : F') =
      (-1 : nonsplitField K F F') ^ (m + 1) *
        (GeneralLinearGroup.det H : nonsplitField K F F') := by
    change algebraMap F' (nonsplitField K F F') ((-1) ^ (m + 1) * z.re) = _
    rw [map_mul, map_pow, map_neg, map_one, ← hzre]
    rfl
  have hιcompat : ∀ x : F, nonsplitConj K F F' (algebraMap F (nonsplitField K F F') x) =
      algebraMap F (nonsplitField K F F') (c.r.restrictNormal F x) := by
    intro x
    rw [c.restrictNormal_eq]
    exact nonsplitConj_embedding K F F' x
  have hτ : ∀ e : F, c.involution (algebraMap F c.Alg e) =
      algebraMap F c.Alg (conjugation K F e) := c.involution_algebraMap
  have hU := nonsplitInvolution_isUnitary K F c.Alg F' c.involution hτ
  have hτcompat : ∀ a : c.Alg, nonsplitInvolution K F c.Alg F' c.involution
      ((1 : nonsplitField K F F') ⊗ₜ[F] a) = (1 : nonsplitField K F F') ⊗ₜ[F] c.involution a := by
    intro a
    have h1 : ∀ b : c.Alg, (1 : nonsplitField K F F') ⊗ₜ[F] b =
        nonsplitEquiv K F c.Alg F' ((1 : F') ⊗ₜ[K] b) := by
      intro b
      rw [nonsplitEquiv_tmul, map_one]
    rw [h1, h1, nonsplitInvolution_equiv, FirstKindInvolution.baseChange_tmul]
  have hcrit := scalarExtension_discriminantClass_eq_zero_iff_norm (F := K) (L := F) (M := M)
    (F' := F') (L' := nonsplitField K F F') (A := ({ toAlgCat := AlgCat.of F c.Alg } : CSA.{u, u} F)) (m := m + 1)
    c.restrictNormal_ne_one (nonsplitConj_ne_one K F F') hιcompat c.isUnitary hU hτcompat
    c.action.descentEquiv f H hH hf d hd
  have hmem : d ∈ normSubgroup F' (nonsplitField K F F') := by
    rw [← hcrit]
    change Brauer.scalarExtension F' c.chartDiscriminantClass = 0
    rw [hzero, map_zero]
  obtain ⟨x, hx⟩ := hmem
  refine ⟨(x : nonsplitField K F F'), ?_⟩
  have hx' : Algebra.norm F' (x : nonsplitField K F F') = (-1) ^ (m + 1) * z.re :=
    congrArg Units.val hx
  rw [mul_comm, ← algebraMap_algebraNorm_eq_mul_star, hx', map_mul, map_pow, map_neg, map_one,
    ← hzre]

end Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle
