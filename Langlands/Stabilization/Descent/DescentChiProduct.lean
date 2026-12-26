import Langlands.Global.Factors.HeckeMultiplicativeProductFormula
import Langlands.Global.AdelicGroupLocalPoints
import Mathlib.Algebra.BigOperators.Finprod

/-! # The product over root fields in MW VII.6.10 (4) -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global HeckeFunctionalEquation Filter Topology
open scoped Classical

/-- One global orbit of indivisible restricted roots, retaining its number
field, character of the idele classes and global argument. -/
structure RootCharacter (F : Type) [Field F] [NumberField F] where
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  [extension : Algebra F K]
  χ : HeckeCharacter K
  c : Kˣ

attribute [instance] RootCharacter.field RootCharacter.numberField RootCharacter.extension

namespace RootCharacter

variable {F : Type} [Field F] [NumberField F] (D : RootCharacter F)

/-- Restrict a place of a root field to the ground field. -/
def below : Place D.K → Place F
  | .inl w => .inl (NumberField.InfinitePlace.comap w (algebraMap F D.K))
  | .inr w => .inr (IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers F) w)

/-- The local value on the projection of the principal idele. -/
def value : Place D.K → ℂˣ
  | .inl w => D.χ.infiniteComponent w (infiniteIdeleProjection D.K w (diagonalUnits D.K D.c))
  | .inr w => D.χ.finiteComponent w (finiteIdeleProjection D.K w (diagonalUnits D.K D.c))

/-- All archimedean places and finite control sets for the character and argument. -/
def control : Finset (Place D.K) :=
  Finset.univ.disjSum (multiplicativeIntegralControl D.χ ∪ nonunitPlaces (diagonalUnits D.K D.c))

/-- Contribution of one orbit at the ground place `v`. -/
def atPlace (v : Place F) : ℂˣ := ∏ᶠ w : Place D.K, if D.below w = v then D.value w else 1

variable {J : Type} [Fintype J] (d : J → RootCharacter F)

def places : Finset (Place F) := Finset.univ.biUnion fun j => (d j).control.image (d j).below

def localLimit (v : Place F) : ℂˣ := ∏ j, (d j).atPlace v

end RootCharacter

open RootCharacter

/-- The character product in (4), for any sufficiently large finite set of
places and with the local limits supplied by the comparison of root factors. -/
def DescentChiProductStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (d : J → RootCharacter F),
    (∀ j, Function.mulSupport (d j).value ⊆ ↑(d j).control ∧
      ∀ U : Finset (Place (d j).K), (d j).control ⊆ U → ∏ w ∈ U, (d j).value w = 1) ∧
    (∀ v ∉ places d, localLimit d v = 1) ∧ (∏ᶠ v, localLimit d v) = 1 ∧
    ∀ S : Finset (Place F), places d ⊆ S → (∏ v ∈ S, localLimit d v) = 1 ∧
      ∀ {X : Type} (l : Filter X) (II : Place F → X → ℂˣ),
        (∀ v ∈ S, Tendsto (II v) l (𝓝 (localLimit d v))) →
        Tendsto (fun z => ∏ v ∈ S, II v z) l (𝓝 1)

end Langlands.Stabilization.Descent
