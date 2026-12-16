import Langlands.Ngo.Nonstandard.CharacterLattices

/-! # Naturality of the comparison of characters -/

noncomputable section

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

/-- A commuting square on rational character spaces with integral vertical maps. -/
def CompatibleSquare {A B C D : BasedDatum} (ψ : Isogeny A B) (χ : Isogeny C D)
    (u : A.X →ₗ[ℤ] C.X) (v : B.X →ₗ[ℤ] D.X) : Prop :=
  ∀ x : B.XQ, u.baseChange ℚ (ψ.pull x) = χ.pull (v.baseChange ℚ x)

/-- The comparison of characters is natural in integral maps and the coefficient ring. -/
def CharacterNaturalityStatement {A B C D : BasedDatum} (ψ : Isogeny A B) (χ : Isogeny C D)
    (R S : Type*) [CommRing R] [CommRing S] : Prop :=
  IsUnit (secondIndex ψ : S) →
  ∀ (φ : R →+* S) (u : A.X →ₗ[ℤ] C.X) (v : B.X →ₗ[ℤ] D.X), CompatibleSquare ψ χ u v →
  ∀ (e : (R ⊗[ℤ] B.X) ≃ₗ[R] (R ⊗[ℤ] A.X)) (e' : (S ⊗[ℤ] D.X) ≃ₗ[S] (S ⊗[ℤ] C.X)),
    IdentifiesCharacters ψ e → IdentifiesCharacters χ e' →
    ∀ z : R ⊗[ℤ] B.X,
      TensorProduct.map φ.toAddMonoidHom.toIntLinearMap u (e z) =
        e' (TensorProduct.map φ.toAddMonoidHom.toIntLinearMap v z)

end Langlands.Ngo.Nonstandard
