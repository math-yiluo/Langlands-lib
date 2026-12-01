import Langlands.GroupScheme.FiniteAlgebraSemilinearInvolution
import Langlands.Algebra.MatrixAlgEquivInnerProof
import Langlands.Group.GL.Maps

/-! # Matrix charts of a semilinear involution

Let `σ` be a multiplication-reversing involution of the `k`-algebra `A`, semilinear for an
automorphism of `k`, and let `κ : R ≃+* R'` be a compatible isomorphism of fields. If both scalar
extensions `R ⊗[k] A` and `R' ⊗[k] A` are identified with full matrix algebras, then in these
charts the unit isomorphism `u ↦ σ_κ(u)⁻¹` is the entrywise application of `κ`, followed by the
inverse transpose and conjugation by a fixed invertible matrix. The proof applies the
Skolem–Noether theorem for matrix algebras to `Y ↦ (σ_κ(Y.map κ⁻¹))ᵀ`, which is an
`R'`-algebra automorphism of the matrix algebra. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct Matrix

namespace Langlands.GroupScheme.FiniteAlgebraUnits.SemilinearInvolution

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {σ : SemilinearInvolution k A}

section Smul

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  {κ : R →+* R'} (hκ : σ.IsConjCompatible κ)

/-- The tensor map is `κ`-semilinear for the scalars of the left factor. -/
theorem tensorMap_smul (c : R) (x : R ⊗[k] A) :
    σ.tensorMap κ hκ (c • x) = κ c • σ.tensorMap κ hκ x := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [smul_add, _root_.map_add, _root_.map_add, hx, hx', smul_add]
  | tmul y a =>
    change σ.tensorMap κ hκ ((c * y) ⊗ₜ[k] a) = κ c • (κ y ⊗ₜ[k] σ a)
    rw [tensorMap_tmul, _root_.map_mul]
    rfl

end Smul

section Chart

variable {R R' : Type u} [Field R] [Field R'] [Algebra k R] [Algebra k R'] {n : ℕ}

/-- **Matrix chart formula.** In matrix charts `s` and `s'` of the two scalar extensions, the
unit isomorphism induced by `σ` and `κ` is `Z ↦ g ((Z.map κ)⁻¹)ᵀ g⁻¹` for a fixed invertible
matrix `g`. -/
theorem exists_matrixChart_unitsEquiv (κ : R ≃+* R') (hκ : σ.IsConjCompatible κ.toRingHom)
    (s : R ⊗[k] A ≃ₐ[R] Matrix (Fin n) (Fin n) R)
    (s' : R' ⊗[k] A ≃ₐ[R'] Matrix (Fin n) (Fin n) R') :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) R', ∀ u : (R ⊗[k] A)ˣ,
      Units.mapEquiv s'.toRingEquiv.toMulEquiv (σ.unitsEquiv κ hκ u) =
        g * GeneralLinear.inverseTranspose n R'
          (Matrix.GeneralLinearGroup.map κ.toRingHom
            (Units.mapEquiv s.toRingEquiv.toMulEquiv u)) * g⁻¹ := by
  classical
  have hκ' := σ.isConjCompatible_symm hκ
  let Ψ := σ.tensorMap κ.toRingHom hκ
  let Ψ' := σ.tensorMap κ.symm.toRingHom hκ'
  have hΨ'Ψ : ∀ x, Ψ' (Ψ x) = x :=
    tensorMap_tensorMap hκ hκ' (fun y => κ.symm_apply_apply y)
  let m := κ.symm.toRingHom.mapMatrix (m := Fin n)
  have hm : ∀ (r : R') (Y : Matrix (Fin n) (Fin n) R'), m (r • Y) = κ.symm r • m Y := by
    intro r Y
    ext i j
    simp [m]
  -- the algebra endomorphism `Y ↦ (σ_κ(Y.map κ⁻¹))ᵀ`
  let χ : Matrix (Fin n) (Fin n) R' →ₐ[R'] Matrix (Fin n) (Fin n) R' :=
    { toFun := fun Y => (s' (Ψ (s.symm (m Y))))ᵀ
      map_one' := by
        simp only [_root_.map_one]
        rw [show Ψ 1 = 1 from tensorMap_one hκ, _root_.map_one, Matrix.transpose_one]
      map_mul' := fun Y Z => by
        simp only [_root_.map_mul]
        rw [show Ψ (s.symm (m Y) * s.symm (m Z)) = Ψ (s.symm (m Z)) * Ψ (s.symm (m Y)) from
          tensorMap_mul hκ _ _, _root_.map_mul, Matrix.transpose_mul]
      map_zero' := by
        simp only [_root_.map_zero, Matrix.transpose_zero]
      map_add' := fun Y Z => by
        simp only [_root_.map_add, Matrix.transpose_add]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, hm, _root_.map_one, _root_.map_smul,
          _root_.map_one]
        rw [show Ψ (κ.symm r • 1) = κ.toRingHom (κ.symm r) • Ψ 1 from tensorMap_smul hκ _ _,
          show Ψ 1 = 1 from tensorMap_one hκ, _root_.map_smul, _root_.map_one,
          Matrix.transpose_smul, Matrix.transpose_one]
        congr 1
        exact κ.apply_symm_apply r }
  have hχ : ∀ Y, χ Y = (s' (Ψ (s.symm (m Y))))ᵀ := fun _ => rfl
  have hinj : Function.Injective χ := by
    intro Y Z h
    rw [hχ, hχ] at h
    have h1 := s'.injective (Matrix.transpose_injective h)
    have h2 : m Y = m Z := s.symm.injective (by rw [← hΨ'Ψ (s.symm (m Y)), h1, hΨ'Ψ])
    ext i j
    have h3 := congrFun (congrFun h2 i) j
    simp only [m, RingHom.mapMatrix_apply, Matrix.map_apply] at h3
    exact κ.symm.injective h3
  have hsurj : Function.Surjective χ :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective χ.toLinearMap from hinj)
  obtain ⟨U, hU⟩ :=
    Langlands.MatrixAlgebra.exists_unit_conj_of_algEquiv (AlgEquiv.ofBijective χ ⟨hinj, hsurj⟩)
  have key : ∀ W : Matrix (Fin n) (Fin n) R, s' (Ψ (s.symm W)) =
      ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) R') : Matrix (Fin n) (Fin n) R')ᵀ *
        (κ.toRingHom.mapMatrix W)ᵀ * (U : Matrix (Fin n) (Fin n) R')ᵀ := by
    intro W
    have h1 : χ (κ.toRingHom.mapMatrix W) = _ := hU (κ.toRingHom.mapMatrix W)
    have h2 : m (κ.toRingHom.mapMatrix W) = W := by
      ext i j
      simp [m]
    rw [hχ, h2] at h1
    rw [← Matrix.transpose_transpose (s' (Ψ (s.symm W))), h1, Matrix.transpose_mul,
      Matrix.transpose_mul, ← Matrix.mul_assoc]
  refine ⟨GeneralLinear.inverseTranspose n R' U, fun u => ?_⟩
  apply Units.ext
  rw [Units.coe_mapEquiv, unitsEquiv_apply, unitsHom_val]
  change s' (Ψ (u⁻¹ : (R ⊗[k] A)ˣ).val) = _
  rw [← s.symm_apply_apply (u⁻¹ : (R ⊗[k] A)ˣ).val, key,
    ← _root_.map_inv (GeneralLinear.inverseTranspose n R') U]
  simp only [Units.val_mul, GeneralLinear.inverseTranspose_coe, inv_inv]
  rfl

end Chart

end Langlands.GroupScheme.FiniteAlgebraUnits.SemilinearInvolution
