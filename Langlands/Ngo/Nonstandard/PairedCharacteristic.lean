import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.Nonstandard.CharacterLattices

/-! # Residue characteristics for a rational pairing -/

noncomputable section

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

/-- The two lattice indices and both height bounds in Ngô's local theorem. -/
def GoodResidueCharacteristic {A B : BasedDatum} (ψ : Isogeny A B) (k : Type*) [Field k] : Prop :=
  GoodPrime ψ (ringChar k) ∧ GoodCharacteristic k A.base ∧ GoodCharacteristic k B.base

/-- Units needed for the split ring comparison over any algebra of the residue field.
If 2 fails to be a unit, both discriminant products are empty. -/
def PairedUnitsStatement {A B : BasedDatum} (ψ : Isogeny A B) (k : Type*) [Field k]
    (R : Type*) [CommRing R] [Algebra k R] : Prop :=
  GoodResidueCharacteristic ψ k →
    IsUnit (firstIndex ψ : R) ∧ IsUnit (secondIndex ψ : R) ∧
    (IsUnit (2 : R) ∨ (IsEmpty A.I ∧ IsEmpty B.I))

/-- The order of the actual image on the integral character lattice. -/
def monodromyOrder {Γ : Type*} [Group Γ] [Finite Γ] (D : BasedDatum) (ρ : Γ →* D.datum.Aut) : ℕ :=
  Nat.card ((RootPairing.Equiv.weightHom D.datum).comp ρ).range

/-- Compatible finite actions have the same character kernel and image order.
The Weyl group orders also coincide. -/
def PairedOrderStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) : Prop :=
  ((RootPairing.Equiv.weightHom A.datum).comp ρ.first).ker =
    ((RootPairing.Equiv.weightHom B.datum).comp ρ.second).ker ∧
  monodromyOrder A ρ.first = monodromyOrder B ρ.second ∧
  Nat.card A.datum.weylGroup = Nat.card B.datum.weylGroup

/-- The numerical Halleck-Dubé criterion for a common action, and its intersection
with the range of Ngô's two height bounds. -/
def PairedGoodAtStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ)
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] : Prop :=
  (ρ.GoodAt p ↔ GoodPrime ψ p ∧ GroupGoodAt A ρ.first p) ∧
  (ringChar k = p →
    ((GoodCharacteristic k A.base ∧ GoodCharacteristic k B.base ∧ ρ.GoodAt p) ↔
      GoodResidueCharacteristic ψ k ∧ ¬ p ∣ monodromyOrder A ρ.first))

end Langlands.Ngo.Nonstandard
