import Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum

/-! # Local splitting of the virtual field centralizer away from the residue characteristic -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- The centralizer of the coefficient field splits after passage to each
common extension of that field and an away-from-p rational local field. -/
def VirtualAwaySplittingStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M] (ρ : M →ₐ[ℚ] End0 X.abelian)
    (g : M) : Prop :=
  let C := Subalgebra.centralizer ℚ (Set.range ρ)
  ρ g = X.frobenius →
  ∃ _ : Algebra M C, IsScalarTower ℚ M C ∧ (∀ a, (algebraMap M C a).val = ρ a) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∀ (W : Type) [Field W] [Algebra M W] [Algebra ℚ_[ℓ] W],
      ∃ n : ℕ, Nonempty (W ⊗[M] C ≃ₐ[W] Matrix (Fin n) (Fin n) W)

end Langlands.Shimura.PEL.KottwitzPointCount
