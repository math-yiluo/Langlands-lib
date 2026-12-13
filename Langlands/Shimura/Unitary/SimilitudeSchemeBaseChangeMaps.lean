import Langlands.Shimura.Unitary.SimilitudeSchemeBaseChange
import Langlands.Shimura.Unitary.SimilitudeSchemeAlgebraMap

/-! # Naturality of scalar extension for similitude schemes -/

set_option autoImplicit false
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

open GroupScheme
universe u

variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (S : CommRingCat.{u}) [Algebra R S]
  {C D : Type u} [Ring C] [Ring D] [Algebra S C] [Algebra S D]
  (σ : AlgebraInvolution R A) (τ : AlgebraInvolution R B)
  (σ₁ : AlgebraInvolution S C) (τ₁ : AlgebraInvolution S D)
  {J κ J' κ' : Type u} [Fintype J] [Fintype κ] [Fintype J'] [Fintype κ']
  (a : Module.Basis J R A) (b : Module.Basis κ R B)
  (c : Module.Basis J' S C) (d : Module.Basis κ' S D)
  (e : S ⊗[R] A ≃ₐ[S] C) (he : ∀ x, e (σ.baseChange S x) = σ₁ (e x))
  (i : S ⊗[R] B ≃ₐ[S] D) (hi : ∀ x, i (τ.baseChange S x) = τ₁ (i x))

local notation "s₀" => WeilGm.baseMap (CommRingCat.of R) S

/-- Identify a pullback with a similitude scheme using a chosen algebra presentation. -/
def presentedBaseChange :
    (GroupScheme.baseChange s₀).obj (groupScheme a σ) ≅ groupScheme c σ₁ :=
  baseChangeIso a σ S ≪≫ congrIso (σ.baseChange S) σ₁ (a.baseChange S) c e he

variable (f : A →ₐ[R] B) (hf : ∀ x, f (σ x) = τ (f x))
  (g : C →ₐ[S] D) (hg : ∀ x, g (σ₁ x) = τ₁ (g x))

private theorem tensor_square (h : ∀ x, i (1 ⊗ₜ[R] f x) = g (e (1 ⊗ₜ[R] x)))
    (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (x : T ⊗[R] A) :
    Algebra.TensorProduct.map (AlgHom.id T T) i.toAlgHom
      (baseChangeTowerEquiv R S T B (Algebra.TensorProduct.map (AlgHom.id T T) f x)) =
    Algebra.TensorProduct.map (AlgHom.id T T) g
      (Algebra.TensorProduct.map (AlgHom.id T T) e.toAlgHom (baseChangeTowerEquiv R S T A x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul t x => exact congrArg (fun y : D => t ⊗ₜ[S] y) (h x)
  | add x y hx hy => simp only [map_add, hx, hy]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- It suffices to check a comparison square on the original algebra generators. -/
theorem presentedBaseChange_naturality
    (h : ∀ x, i (1 ⊗ₜ[R] f x) = g (e (1 ⊗ₜ[R] x))) :
    (GroupScheme.baseChange s₀).map (mapHom σ τ a b f hf) ≫
        (presentedBaseChange S τ τ₁ b d i hi).hom =
      (presentedBaseChange S σ σ₁ a c e he).hom ≫ mapHom σ₁ τ₁ c d g hg := by
  apply hom_ext_points
  intro T x
  apply (pointsEquiv d τ₁ T).injective
  simp only [presentedBaseChange, congrIso, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc]
  rw [mapHom_points _ _ _ _ i.toAlgHom hi, baseChangeIso_hom_points,
    mapHom_points σ₁ τ₁ c d g hg, mapHom_points _ _ _ _ e.toAlgHom he, baseChangeIso_hom_points]
  let _ := WeilGm.restrictedSectionsAlgebra (CommRingCat.of R) S T
  let _ := WeilGm.restrictedSectionsScalarTower (CommRingCat.of R) S T
  simp only [basePointsEquiv, MulEquiv.trans_apply]
  rw [baseChangePointsEquiv_comp s₀ (mapHom σ τ a b f hf), mapHom_points σ τ a b f hf]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact tensor_square S e i f g h (WeilGm.restrictedSections (CommRingCat.of R) S T)
      (pointsEquiv a σ ((Over.map s₀).obj T)
        (baseChangePointsEquiv s₀ (groupScheme a σ) T x)).val.1.val
  · exact Units.ext rfl

end Langlands.Shimura.AlgebraInvolution.SchemeModel
