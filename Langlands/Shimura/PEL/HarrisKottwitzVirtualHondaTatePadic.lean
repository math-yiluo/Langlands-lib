import Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum
import Langlands.Shimura.Unitary.KottwitzLocalTestDatum

/-! # The centralizer of the field action at p -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct Padic

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

/-- The matching field norm yields a faithful realization of the rational
centralizer over the p-adics in twice the dimension of the virtual variety. -/
def VirtualPadicCommutantStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (U : FrobeniusExtension.{0} p r) (X : VirtualTwist v r) {M : Type} [Field M] [Algebra ℚ M]
    (ρ : M →ₐ[ℚ] End0 X.abelian) (g : M) (d : ℕ) : Prop :=
  let C := Subalgebra.centralizer ℚ (Set.range ρ)
  let τ := U.frobenius.restrictScalars ℚ
  ρ g = X.frobenius → X.abelian.HasRelativeDimension d → g ≠ 0 →
  (∃ b : U.field.Carrier ⊗[ℚ] M, ((List.range r).map fun i =>
    AlgebraInvolution.changeCoefficients (τ ^ i).toAlgHom b).prod = (1 : U.field.Carrier) ⊗ₜ[ℚ] g) →
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[p] V), FiniteDimensional ℚ_[p] V ∧
    Module.finrank ℚ_[p] V = 2 * d ∧
      ∃ F : ℚ_[p] ⊗[ℚ] C →ₐ[ℚ_[p]] Module.End ℚ_[p] V, Function.Injective F

end Langlands.Shimura.PEL.KottwitzPointCount
