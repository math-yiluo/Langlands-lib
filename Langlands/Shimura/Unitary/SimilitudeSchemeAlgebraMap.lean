import Langlands.Shimura.Unitary.InvolutionBaseChangeTower
import Langlands.Shimura.Unitary.RationalGroupScheme
import Langlands.GroupScheme.CorepresentedPoints

/-! # Maps of affine similitude schemes under algebra homomorphisms -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.AlgebraInvolution

universe u v w z

variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (σ : AlgebraInvolution R A) (τ : AlgebraInvolution R B)
  (f : A →ₐ[R] B) (hf : ∀ a, f (σ a) = τ (f a))

section Tensor

variable (S : Type z) [CommRing S] [Algebra R S]

include hf in
private theorem tensorMap_involution (x : S ⊗[R] A) :
    Algebra.TensorProduct.map (AlgHom.id S S) f (σ.baseChange S x) =
      τ.baseChange S (Algebra.TensorProduct.map (AlgHom.id S S) f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp only [baseChange_tmul, Algebra.TensorProduct.map_tmul, hf]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An equivariant algebra map induces a similitude homomorphism on each scalar extension. -/
def mapAlgebra :
    (σ.baseChange S).similitudes →* (τ.baseChange S).similitudes :=
  (σ.baseChange S).map (τ.baseChange S)
    (Algebra.TensorProduct.map (AlgHom.id S S) f).toRingHom (RingHom.id S)
    (tensorMap_involution σ τ f hf S)
    (fun s => (Algebra.TensorProduct.map (AlgHom.id S S) f).commutes s)

@[simp] theorem mapAlgebra_unit (x : (σ.baseChange S).similitudes) :
    ((mapAlgebra σ τ f hf S x).val.1 : S ⊗[R] B) =
      Algebra.TensorProduct.map (AlgHom.id S S) f (x.val.1 : S ⊗[R] A) := rfl

@[simp] theorem mapAlgebra_multiplier (x : (σ.baseChange S).similitudes) :
    (τ.baseChange S).multiplier (mapAlgebra σ τ f hf S x) =
      (σ.baseChange S).multiplier x :=
  Units.ext rfl

end Tensor

private theorem tensorMap_changeCoefficients {S T : CommAlgCat.{z} R}
    (c : S ⟶ T) (x : S ⊗[R] A) :
    Algebra.TensorProduct.map (AlgHom.id T T) f (changeCoefficients c.hom x) =
      changeCoefficients c.hom (Algebra.TensorProduct.map (AlgHom.id S S) f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

namespace SchemeModel

open GroupScheme

variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (σ : AlgebraInvolution R A) (τ : AlgebraInvolution R B)
  {κ : Type u} [Fintype κ] {κ' : Type u} [Fintype κ']
  (b : Module.Basis κ R A) (d : Module.Basis κ' R B)
  (f : A →ₐ[R] B) (hf : ∀ a, f (σ a) = τ (f a))

local notation "R₀" => CommRingCat.of R

private def similitudeFunctorMap : σ.similitudeFunctor ⟶ τ.similitudeFunctor where
  app S := GrpCat.ofHom (mapAlgebra σ τ f hf S)
  naturality S T c := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact Units.ext (tensorMap_changeCoefficients f c (x.val.1 : S ⊗[R] A))
    · exact Units.ext rfl

/-- The homomorphism of affine similitude schemes induced by an equivariant algebra map. -/
def mapHom : groupScheme b σ ⟶ groupScheme d τ :=
  Corepresented.groupSchemeMap (R := R₀)
    (σ.similitudeCorepresentableBy b) (τ.similitudeCorepresentableBy d)
    (similitudeFunctorMap σ τ f hf)

/-- The scheme homomorphism on a test scheme applies the algebra map over its sections. -/
theorem mapHom_points (T : Over (Spec R₀)) (x : T ⟶ (groupScheme b σ).X) :
    pointsEquiv d τ T (x ≫ (mapHom σ τ b d f hf).hom.hom) =
      mapAlgebra σ τ f hf ((algΓ R₀).obj T).unop (pointsEquiv b σ T x) :=
  Corepresented.groupSchemeMap_points _ _ _ x

/-- The scheme homomorphism on an affine test applies the scalar-extended algebra map. -/
theorem mapHom_affinePoints (S : CommAlgCat R₀)
    (x : (algSpec R₀).obj (op S) ⟶ (groupScheme b σ).X) :
    affinePointsEquiv d τ S (x ≫ (mapHom σ τ b d f hf).hom.hom) =
      mapAlgebra σ τ f hf S (affinePointsEquiv b σ S x) :=
  Corepresented.groupSchemeMap_affinePoints _ _ _ x

variable (e : A ≃ₐ[R] B) (he : ∀ a, e (σ a) = τ (e a))

private theorem congrIso_left_inv :
    mapHom σ τ b d e.toAlgHom he ≫
      mapHom τ σ d b e.symm.toAlgHom (equiv_symm_involution σ τ e he) =
        𝟙 (groupScheme b σ) := by
  apply hom_ext_points
  intro T x
  apply (pointsEquiv b σ T).injective
  let forward : ∀ a, e.toAlgHom (σ a) = τ (e.toAlgHom a) := he
  let backward : ∀ a, e.symm.toAlgHom (τ a) = σ (e.symm.toAlgHom a) :=
    equiv_symm_involution σ τ e he
  change pointsEquiv b σ T
      (x ≫ (mapHom σ τ b d e.toAlgHom forward).hom.hom ≫
        (mapHom τ σ d b e.symm.toAlgHom backward).hom.hom) =
    pointsEquiv b σ T (x ≫ 𝟙 _)
  rw [← Category.assoc, mapHom_points τ σ d b e.symm.toAlgHom backward,
    mapHom_points σ τ b d e.toAlgHom forward, Category.comp_id]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    rw [mapAlgebra_unit, mapAlgebra_unit]
    let S := ((algΓ R₀).obj T).unop
    exact (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e).symm_apply_apply _
  · exact Units.ext rfl

/-- Equivariantly isomorphic algebras have isomorphic similitude schemes for any finite bases. -/
def congrIso : groupScheme b σ ≅ groupScheme d τ where
  hom := mapHom σ τ b d e.toAlgHom he
  inv := mapHom τ σ d b e.symm.toAlgHom (equiv_symm_involution σ τ e he)
  hom_inv_id := congrIso_left_inv σ τ b d e he
  inv_hom_id :=
    congrIso_left_inv τ σ d b e.symm (equiv_symm_involution σ τ e he)

end SchemeModel

end Langlands.Shimura.AlgebraInvolution
