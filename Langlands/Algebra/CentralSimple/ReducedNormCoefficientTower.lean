import Langlands.Algebra.ReducedNormScalarExtension

/-! # Reduced norms under scalar extension on every test algebra -/

noncomputable section

universe u

open scoped TensorProduct
open Langlands.Brauer Langlands.ReducedNorm

namespace Langlands.CentralSimple

variable {K : Type u} [Field K] (A : CSA.{u, u} K)
  (L : Type u) [Field L] [Algebra K L]

/-- The tensor identification for a test algebra over the new coefficient field. -/
def coefficientTowerEquiv (R : Type u) [CommRing R] [Algebra K R] [Algebra L R]
    [IsScalarTower K L R] : R ⊗[L] (L ⊗[K] A) ≃ₐ[R] R ⊗[K] A :=
  (Algebra.TensorProduct.assoc K L R R L A).symm.trans
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid L R R)
      (AlgEquiv.refl : A ≃ₐ[K] A))

@[simp] theorem coefficientTowerEquiv_tmul (R : Type u) [CommRing R] [Algebra K R] [Algebra L R]
    [IsScalarTower K L R] (r : R) (l : L) (a : A) :
    coefficientTowerEquiv A L R (r ⊗ₜ[L] (l ⊗ₜ[K] a)) = (l • r) ⊗ₜ[K] a := by
  simp [coefficientTowerEquiv, Algebra.smul_def, mul_comm]

/-- The reduced norm of the scalar-extended algebra agrees with the original norm
on every commutative test algebra over the extension field. -/
theorem reducedNorm_coefficientTowerEquiv (R : Type u) [CommRing R] [Algebra K R] [Algebra L R]
    [IsScalarTower K L R] (x : R ⊗[L] (L ⊗[K] A)) :
    reducedNorm L (baseChange L A) R x = reducedNorm K A R (coefficientTowerEquiv A L R x) := by
  let E := AlgebraicClosure L
  let S := E ⊗[L] R
  let f : R →ₐ[L] S := Algebra.TensorProduct.includeRight
  let e := (exists_matrix_chart_reducedDegree K A E).some
  let e' := (baseChangeTowerEquiv L E A).trans e
  have hf : Function.Injective f := Algebra.TensorProduct.includeRight_injective
    (FaithfulSMul.algebraMap_injective L E)
  apply hf
  change f _ = (f.restrictScalars K) _
  erw [← reducedNorm_naturality L (baseChange L A) f,
    ← reducedNorm_naturality K A (f.restrictScalars K),
    reducedNorm_eq_det_fintype L (baseChange L A) e', reducedNorm_eq_det K A e]
  apply congrArg Matrix.det
  change splittingMap ((baseChangeTowerEquiv L E A).trans e) S
      (Algebra.TensorProduct.map f (AlgHom.id L (L ⊗[K] A)) x) = _
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    induction y using TensorProduct.inductionOn with
    | tmul l a =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, coefficientTowerEquiv_tmul,
        splittingMap_tmul, AlgEquiv.trans_apply, baseChangeTowerEquiv_tmul]
      have h₁ : e ((l • (1 : E)) ⊗ₜ[K] a) = (algebraMap L E l) • e (1 ⊗ₜ[K] a) := by
        rw [show l • (1 : E) = (algebraMap L E l) • (1 : E) by simp [Algebra.smul_def],
          ← TensorProduct.smul_tmul', map_smul]
      rw [h₁]
      ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
      simp [Algebra.smul_def, IsScalarTower.algebraMap_apply L E S, mul_assoc, mul_left_comm]
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

/-- The tensor identification is natural in the test algebra. -/
theorem coefficientTowerEquiv_naturality
    {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra L R]
    [Algebra K S] [Algebra L S] [IsScalarTower K L R] [IsScalarTower K L S]
    (f : R →ₐ[L] S) (x : R ⊗[L] (L ⊗[K] A)) :
    coefficientTowerEquiv A L S (Algebra.TensorProduct.map f (AlgHom.id L (L ⊗[K] A)) x) =
      Algebra.TensorProduct.map (f.restrictScalars K) (AlgHom.id K A) (coefficientTowerEquiv A L R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    induction y using TensorProduct.inductionOn with
    | tmul l a => simp [map_smul]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

end Langlands.CentralSimple
