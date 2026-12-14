import Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum

/-! # Multiplicity one from a faithful realization at p -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A faithful p-adic realization in twice the geometric dimension suffices
to obtain a virtual factor with scalar commutant. -/
def VirtualMultiplicityOneStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M] [IsTotallyComplex M]
    (ρ : M →ₐ[ℚ] End0 X.abelian) (g : M) (d : ℕ) (V : Type)
    [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] : Prop :=
  let C := Subalgebra.centralizer ℚ (Set.range ρ)
  Function.Injective ρ → ρ g = X.frobenius → X.abelian.HasRelativeDimension d →
  Module.finrank ℚ_[p] V = 2 * d →
  (∃ F : ℚ_[p] ⊗[ℚ] C →ₐ[ℚ_[p]] Module.End ℚ_[p] V, Function.Injective F) →
  ∃ (Y : VirtualTwist v r) (τ : M →ₐ[ℚ] End0 Y.abelian),
    Function.Injective τ ∧ τ g = Y.frobenius ∧
    ∀ f : End0 Y.abelian, f ∈ τ.range ↔ ∀ a, Commute (τ a) f

end Langlands.Shimura.PEL.KottwitzPointCount
