import Langlands.AbelianScheme.FiniteProductAbelianScheme
import Langlands.AbelianScheme.PrimeToP

/-! # Matrix coordinates on finite powers of abelian schemes -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- The projections and inclusions of a power give matrix coordinates on
endomorphisms after applying any additive functor to a linear category. -/
def VirtualPowerCoordinatesStatement {S : Scheme.{0}} (A : AbelianScheme S) (m : ℕ) : Prop :=
  ∃ (P : AbelianScheme S) (ι : Fin m → (A ⟶ P)) (π : Fin m → (P ⟶ A)),
    (∀ i j, ι i ≫ π j = if i = j then 𝟙 A else 0) ∧ (∑ i, π i ≫ ι i) = 𝟙 P ∧
    ∀ (R : Type) [CommRing R] (C : Type 1) [Category.{0} C] [Preadditive C] [Linear R C]
      (F : AbelianScheme S ⥤ C) [F.Additive],
      ∃ e : End (F.obj P) ≃ₐ[R] Matrix (Fin m) (Fin m) (End (F.obj A)),
        ∀ f i j, (e f i j).asHom = F.map (ι j) ≫ f.asHom ≫ F.map (π i)

end Langlands.Shimura.PEL.KottwitzPointCount
