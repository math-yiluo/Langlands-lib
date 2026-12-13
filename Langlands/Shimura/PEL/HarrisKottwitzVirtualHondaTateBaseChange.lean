import Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum

/-! # From a twist over a finite field to a virtual object -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.GaloisRepresentation

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- An invertible prime-local twist of genuine Frobenius over a field of
size `p ^ r` gives a virtual twist at the prescribed place and period. -/
def VirtualFiniteBaseChangeStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p)) (r : ℕ)
    {k : Type} [Field k] [Finite k] (A : AbelianScheme (Spec (.of k))) (u : (EndP p A)ˣ) : Prop :=
  0 < r → ringChar k = p → Nat.card k = p ^ r →
  ∃ (X : VirtualTwist v r) (e : End0 A →ₐ[ℚ] End0 X.abelian),
    Function.Injective e ∧ e (endPToEnd0 p A u * endToEnd0 A (fieldFrobenius A)) = X.frobenius

end Langlands.Shimura.PEL.KottwitzPointCount
