import Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum

/-! # Powers of a virtual twist -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A power in the virtual category with ordinary integral coordinates and
with scalar diagonal Frobenius in the associated matrix algebra. -/
def VirtualAmplificationStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) (m : ℕ) : Prop :=
  ∃ (Y : VirtualTwist v r) (ι : Fin m → (X.abelian ⟶ Y.abelian))
    (π : Fin m → (Y.abelian ⟶ X.abelian))
    (e : End0 Y.abelian ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (End0 X.abelian)),
    (∀ i j, ι i ≫ π j = if i = j then 𝟙 X.abelian else 0) ∧
    (∑ i, π i ≫ ι i) = 𝟙 Y.abelian ∧
    (∀ f i j, (e f i j).asHom = comp0 _ _ _ (homToHom0 (ι j))
      (comp0 _ _ _ f.asHom (homToHom0 (π i)))) ∧
    e Y.frobenius = Matrix.scalar (Fin m) X.frobenius

end Langlands.Shimura.PEL.KottwitzPointCount
