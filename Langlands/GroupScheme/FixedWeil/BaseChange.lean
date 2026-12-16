import Langlands.GroupScheme.FixedWeil
import Langlands.GroupScheme.AffineWeilBaseChange
import Langlands.GroupScheme.AffineWeilTorusAdjunction
import Langlands.GroupScheme.IntegralModel.AffineComparison

/-! # Base change for fixed Weil points -/

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.GroupScheme.FixedWeil

open AffineWeil.BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R B X : Type u} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup X]
  (S : Type u) [CommRing S] [Algebra R S] {W : Type v} [Group W]
  (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X))

/-- Action on the algebra of the pulled-back cover. -/
def baseAction : W →* ((S ⊗[R] B) →ₐ[S] (S ⊗[R] B)) where
  toFun w := Algebra.TensorProduct.lTensor (S := S) S (ρ w)
  map_one' := by rw [map_one]; exact Algebra.TensorProduct.map_id
  map_mul' g h := by
    rw [map_mul]
    exact Algebra.TensorProduct.map_id_comp (ρ g) (ρ h)

local instance testAlgebra (A : CommAlgCat.{u} (CommRingCat.of S)) :
    Algebra R A := Algebra.compHom A (algebraMap R S)

local instance testTower (A : CommAlgCat.{u} (CommRingCat.of S)) :
    IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl

theorem tensorEquiv_act (A : CommAlgCat.{u} (CommRingCat.of S)) (w : W)
    (z : (S ⊗[R] B) ⊗[S] A) :
    tensorEquiv R B S A (act (baseAction S ρ) A w z) =
      act ρ ((AffineWeil.restrictScalars R S).obj A) w (tensorEquiv R B S A z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul d a =>
    induction d using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul s b =>
      change tensorEquiv R B S A ((s ⊗ₜ[R] ρ w b) ⊗ₜ[S] a) =
        Algebra.TensorProduct.map (ρ w) (AlgHom.id R A)
          (tensorEquiv R B S A ((s ⊗ₜ[R] b) ⊗ₜ[S] a))
      rw [tensorEquiv_tmul, tensorEquiv_tmul, Algebra.TensorProduct.map_tmul]
      rfl

/-- Cancelling the extra scalar factor takes equivariant points to equivariant points. -/
def cancelHom (A : CommAlgCat.{u} (CommRingCat.of S)) :
    points (baseAction S ρ) τ A →* points ρ τ ((AffineWeil.restrictScalars R S).obj A) :=
  ((MonoidHom.compHom (Units.map (tensorEquiv R B S A).toAlgHom.toMonoidHom)).comp
    (points (baseAction S ρ) τ A).subtype).codRestrict _ (by
      intro χ w x
      apply Units.ext
      let e := tensorEquiv R B S A
      change e (χ.val (.ofAdd (τ w x)) : (S ⊗[R] B) ⊗[S] A) =
        act ρ ((AffineWeil.restrictScalars R S).obj A) w
          (e (χ.val (.ofAdd x) : (S ⊗[R] B) ⊗[S] A))
      rw [χ.property w x]
      exact tensorEquiv_act S ρ A w _)

/-- Cancellation on the groups of points. -/
def cancelEquiv (A : CommAlgCat.{u} (CommRingCat.of S)) :
    points (baseAction S ρ) τ A ≃* points ρ τ ((AffineWeil.restrictScalars R S).obj A) where
  __ := cancelHom S ρ τ A
  invFun ψ := ⟨(Units.map (tensorEquiv R B S A).symm.toAlgHom.toMonoidHom).comp ψ.val, by
    intro w x
    apply Units.ext
    let e := tensorEquiv R B S A
    change e.symm (ψ.val (.ofAdd (τ w x)) : B ⊗[R] A) =
      act (baseAction S ρ) A w (e.symm (ψ.val (.ofAdd x) : B ⊗[R] A))
    apply e.injective
    rw [e.apply_symm_apply, tensorEquiv_act S ρ, e.apply_symm_apply, ψ.property w x]
    rfl⟩
  left_inv χ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    apply Units.ext
    exact (tensorEquiv R B S A).symm_apply_apply _
  right_inv ψ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    apply Units.ext
    exact (tensorEquiv R B S A).apply_symm_apply _

/-- Base change commutes with the fixed Weil functor on affine test rings. -/
def baseIso :
    AffineWeil.restrictScalars R S ⋙ pointFunctor ρ τ ≅ pointFunctor (baseAction S ρ) τ :=
  (NatIso.ofComponents (F := pointFunctor (baseAction S ρ) τ)
    (G := AffineWeil.restrictScalars R S ⋙ pointFunctor ρ τ)
    (fun A => (cancelEquiv S ρ τ A).toGrpIso) (by
      intro A C f
      apply GrpCat.ext
      intro χ
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      apply Units.ext
      exact DFunLike.congr_fun (tensorEquiv_naturality R B S f)
        (χ.val x : (S ⊗[R] B) ⊗[S] A))).symm

variable {G : GroupScheme (Spec (CommRingCat.of R))}
  (j : G.affinePointFunctor ⟶ pointFunctor ρ τ)

/-- Pull a comparison with the fixed Weil functor back to `S`. -/
def baseComparison :
    ((baseChange (Spec.algebraMap R S)).obj G).affinePointFunctor ⟶
      pointFunctor (baseAction S ρ) τ :=
  (AffinePointComparison.scalarIso S G).hom ≫
    Functor.whiskerLeft (AffineWeil.restrictScalars R S) j ≫ (baseIso S ρ τ).hom

/-- Invertibility on `F`-algebras is preserved by this construction for any
intermediate algebra `S`, using the composite `R → S → F`. -/
theorem isIso_baseComparison (F : Type u) [CommRing F] [Algebra S F]
    (hj : letI : Algebra R F := Algebra.compHom F (algebraMap R S)
          IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars R F) j)) :
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars S F) (baseComparison S ρ τ j)) := by
  have : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars S F)
      (Functor.whiskerLeft (AffineWeil.restrictScalars R S) j)) := hj
  unfold baseComparison
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp]
  infer_instance

end Langlands.GroupScheme.FixedWeil
