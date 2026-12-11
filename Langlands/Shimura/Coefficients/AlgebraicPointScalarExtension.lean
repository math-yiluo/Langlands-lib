import Langlands.Shimura.Unitary.SimilitudeCoefficientConjugation
import Langlands.LinearAlgebra.IntertwiningEigenvalues

/-! # Scalar extension of an algebraic action at a point -/

noncomputable section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule Module.End Langlands.LinearAlgebra

namespace Langlands.Shimura.AlgebraInvolution

universe u v w

section ScalarExtension

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  {A : Type v} [Ring A] [Algebra R A] {σ : AlgebraInvolution R A}
  {W : Type w} [AddCommGroup W] [Module R W]

/-- Extending scalars on the action at a point intertwines it with the
algebraic action at the scalar-extended point. -/
def AlgebraicRepresentation.actBaseChangeIntertwiner
    (ρ : σ.AlgebraicRepresentation W) (g : σ.Points S) :
    {e : T ⊗[S] (S ⊗[R] W) ≃ₗ[T] T ⊗[R] W //
      ∀ x, e (((ρ.act S g).toLinearMap.baseChange T) x) =
        ρ.act T (σ.pointsMap (IsScalarTower.toAlgHom R S T) g) (e x)} := by
  let e := cancelBaseChange R S T T W
  let f := IsScalarTower.toAlgHom R S T
  have he (y : S ⊗[R] W) : e (1 ⊗ₜ[S] y) = f.toLinearMap.rTensor W y := by
    induction y using TensorProduct.inductionOn with
    | tmul s y =>
      simp [e, f, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  refine ⟨e, ?_⟩
  let P := (ρ.act S g).toLinearMap.baseChange T
  let Q := (ρ.act T (σ.pointsMap f g)).toLinearMap
  have hc : e.toLinearMap.comp P = Q.comp e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t y
    have ht (x : S ⊗[R] W) : t ⊗ₜ[S] x = t • ((1 : T) ⊗ₜ[S] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change e (P (t ⊗ₜ[S] y)) = Q (e (t ⊗ₜ[S] y))
    rw [ht, map_smul P, map_smul e, map_smul e, map_smul Q]
    change t • e (1 ⊗ₜ[S] ρ.act S g y) = t • Q (e (1 ⊗ₜ[S] y))
    rw [he, he]
    congr 1
    exact (ρ.naturality f g y).symm
  exact DFunLike.congr_fun hc

end ScalarExtension

section RationalPoints

variable {A : Type v} [Ring A] [Algebra ℚ A] {σ : AlgebraInvolution ℚ A}
  {K : Type u} [Field K] [Algebra ℚ K] {W : Type w} [AddCommGroup W] [Module K W]
  {S T : Type u} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T] [Algebra S T]
  [Algebra ℚ S] [Algebra ℚ T] [IsScalarTower ℚ S T] [IsScalarTower K S T]
  {L : Type*} [CommRing L] [Algebra ℚ L]

/-- For a representation evaluated through a map from the rational point
group, scalar extension carries the eigenvalues to the action evaluated
through the composite map. -/
theorem AlgebraicRepresentation.hasEigenvalue_actVia_baseChange_iff
    (ρ : (σ.baseChange K).AlgebraicRepresentation W)
    (φ : L →ₐ[ℚ] S) (a : σ.Points L) (z : T) :
    HasEigenvalue ((ρ.actVia φ a).toLinearMap.baseChange T) z ↔
      HasEigenvalue (ρ.actVia ((IsScalarTower.toAlgHom ℚ S T).comp φ) a).toLinearMap z := by
  let g := σ.towerPoints K S (σ.pointsMap φ a)
  let e := ρ.actBaseChangeIntertwiner (T := T) g
  have hg :
      (σ.baseChange K).pointsMap (IsScalarTower.toAlgHom K S T) g =
        σ.towerPoints K T (σ.pointsMap ((IsScalarTower.toAlgHom ℚ S T).comp φ) a) := by
    rw [pointsMap_towerPoints σ K _ (IsScalarTower.toAlgHom ℚ S T) (fun _ => rfl),
      pointsMap_apply_apply]
  change HasEigenvalue ((ρ.act S g).toLinearMap.baseChange T) z ↔ _
  rw [show (ρ.actVia ((IsScalarTower.toAlgHom ℚ S T).comp φ) a).toLinearMap =
      (ρ.act T ((σ.baseChange K).pointsMap (IsScalarTower.toAlgHom K S T) g)).toLinearMap by
    rw [hg]
    rfl]
  exact hasEigenvalue_iff_of_intertwines e.val e.property z

end RationalPoints

end Langlands.Shimura.AlgebraInvolution
