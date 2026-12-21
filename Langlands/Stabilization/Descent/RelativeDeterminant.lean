import Langlands.Stabilization.Coefficient.Global
import Mathlib.Algebra.Exact.Basic

/-! # The relative determinant in the Levi coefficient -/

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter

/-- The determinant adjustment of MW VI.6.2 on a relative torus with compatible
character lattices. The maps go from relative to Levi to ambient characters. -/
def RelativeDeterminantStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L R : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {b : W → ComplexGL R.n}
    {D : EndoscopicDatum L a} {E : EndoscopicDatum R b}
    (A : GlobalData F D) (B : GlobalData F E)
    {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (θ : X ≃ₗ[ℤ] X) (ι : X →ₗ[ℤ] B.G.splitLattice)
    (q : B.G.splitLattice →ₗ[ℤ] A.G.splitLattice),
    Function.Injective ι → Function.Exact ι q → Function.Surjective q →
    (∀ x, ι (θ x) = B.θ (ι x)) → (∀ y, q (B.θ y) = A.θ (q y)) →
    let d := 1 - θ.toLinearMap
    (∀ x, d (d x) = 0 → d x = 0) ∧
    0 < quotientDet ℚ θ ∧ j B = quotientDet ℚ θ * j A ∧
    (j A)⁻¹ * j B = quotientDet ℚ θ ∧
    iPrimeLevi A B = quotientDet ℚ θ * iLevi D E

end Langlands.Stabilization.Descent
