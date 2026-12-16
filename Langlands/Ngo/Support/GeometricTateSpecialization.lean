import Langlands.Ngo.Support.GeometricTatePolarization
import Mathlib.RepresentationTheory.Basic

/-! # Specialization between polarized geometric Tate spaces -/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Support

open CommGroupScheme AbelianScheme

/-- A single complement to the image of `i` works for every pair of actions
on the target group space and quotient space preserving the form, making
the projection equivariant and fixing the specialization image pointwise. -/
def HasStableTateComplement {F : Type*} [Field F]
    {V W A B : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (σ : V →ₗ[F] W) (p : W →ₗ[F] B) (ω : LinearMap.BilinForm F W) (i : A →ₗ[F] B) : Prop :=
  ∃ U : Submodule F B, IsCompl (LinearMap.range i) U ∧
    ∀ (Γ : Type v) [Group Γ] (ρ : Representation F Γ W) (τ : Representation F Γ B),
      (∀ g x y, ω (ρ g x) (ρ g y) = ω x y) →
      (∀ g x, p (ρ g x) = τ g (p x)) →
      (∀ g x, ρ g (σ x) = σ x) →
      ∀ g x, x ∈ U → τ g x ∈ U

/-- The rank inequality and stable splitting for a pairing-preserving map
from the special to the generic geometric Tate space. -/
def GeometricTateSpecializationStatement : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
    (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 → (ℓ : K) ≠ 0 →
    ∀ (G : CommGroupScheme (Spec (CommRingCat.of k)))
      (H : CommGroupScheme (Spec (CommRingCat.of K))) (d : ℕ),
      SmoothOfRelativeDimension d G.X.hom → ConnectedSpace G.X.left →
      SmoothOfRelativeDimension d H.X.hom → ConnectedSpace H.X.left →
    ∀ (A : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ A.toCommGroupScheme)
      (B : AbelianScheme (Spec (CommRingCat.of K))) (r : H ⟶ B.toCommGroupScheme),
      IsGeometricChevalleyQuotient G A q → IsGeometricChevalleyQuotient H B r →
    ∀ (ω : LinearMap.BilinForm (PadicAlgCl ℓ) (G.TateSpace ℓ))
      (η : LinearMap.BilinForm (PadicAlgCl ℓ) (H.TateSpace ℓ)),
      IsTatePolarizationAt ℓ A q ω → IsTatePolarizationAt ℓ B r η →
    ∀ σ : G.TateSpace ℓ →ₗ[PadicAlgCl ℓ] H.TateSpace ℓ,
      (∀ x y, η (σ x) (σ y) = ω x y) →
      (∀ δ ε : ℕ, HasAffineDimension G δ → HasAffineDimension H ε → ε ≤ δ) ∧
      ∀ β : A.toCommGroupScheme.TateSpace ℓ →ₗ[PadicAlgCl ℓ] G.TateSpace ℓ,
        (tateSpaceMap ℓ q).comp β = LinearMap.id →
        let i := ((tateSpaceMap ℓ r).comp σ).comp β
        Function.Injective i ∧ HasStableTateComplement.{v} σ (tateSpaceMap ℓ r) η i

end Langlands.Ngo.Support
