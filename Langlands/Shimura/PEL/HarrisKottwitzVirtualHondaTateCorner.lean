import Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum

/-! # A virtual summand with scalar commutant -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A matrix description of the field centralizer gives a virtual factor
on which the field acts with scalar commutant. -/
def VirtualScalarCommutantStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M] (ρ : M →ₐ[ℚ] End0 X.abelian)
    (g : M) : Prop :=
  let C := Subalgebra.centralizer ℚ (Set.range ρ)
  ρ g = X.frobenius →
  (∃ (m : ℕ) (u : Matrix (Fin m) (Fin m) M ≃ₐ[ℚ] C), 0 < m ∧
    ∀ a, (u (Matrix.scalar _ a)).val = ρ a) →
  ∃ (Y : VirtualTwist v r) (τ : M →ₐ[ℚ] End0 Y.abelian),
    Function.Injective τ ∧ τ g = Y.frobenius ∧
    ∀ f : End0 Y.abelian, f ∈ τ.range ↔ ∀ a, Commute (τ a) f

end Langlands.Shimura.PEL.KottwitzPointCount
