import Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum

/-! # The rational Tate action on a virtual twist -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- The scalar extension of the rational endomorphism action on Tate space
is injective and contains every operator commuting with virtual Frobenius. -/
def VirtualTwistTateStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  let T := Over.mk (𝟙 (Spec (.of (LocalResidueClosure v.1))))
  let V := Rational X.abelian T ℓ
  let ρ := rationalEndAction T ℓ X.abelian
  let ρ' := AlgHom.liftEquiv ℚ ℚ_[ℓ] (End0 X.abelian) (Module.End ℚ_[ℓ] V) ρ
  ℓ ≠ p → Function.Injective ρ' ∧ ∀ f, Commute f (ρ X.frobenius) → f ∈ ρ'.range

end Langlands.Shimura.PEL.KottwitzPointCount
