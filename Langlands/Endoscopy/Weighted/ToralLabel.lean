import Langlands.Ngo.Nonstandard.CharacterComparisonProof
import Mathlib.RingTheory.Valuation.Basic

/-! # Successive graded toral parameters and rational isogenies -/

noncomputable section

open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

/-- Graded coordinates for a tame extension with chosen roots of a uniformizer.
Only the additive laws of reduction on the valuation pieces are needed. -/
structure GradedField (K k : Type*) [Field K] [Field k] where
  val : AddValuation K (WithTop ℚ)
  piece : ℚ → AddSubgroup K
  mem_piece : ∀ (r : ℚ) (x : K), x ∈ piece r ↔ (r : WithTop ℚ) ≤ val x
  reduce : ∀ r, piece r →+ k
  ker_reduce : ∀ r (x : piece r), reduce r x = 0 ↔ (r : WithTop ℚ) < val x
  tame : ∀ (r : ℚ) (x : K), val x = (r : WithTop ℚ) → ¬ ringChar k ∣ r.den

/-- A toral Lie vector evaluated on integral characters. -/
abbrev ToralPoint (D : BasedDatum) (K : Type*) [Field K] := D.X →ₗ[ℤ] K

/-- Depths and leading vectors before the Levi Weyl quotient. -/
abbrev ToralLabel (D : BasedDatum) (k : Type*) [Field k] := List (ℚ × ToralPoint D k)

variable {K k : Type*} [Field K] [Field k] {D A B : BasedDatum}

/-- Regularity for the ambient roots, even when conjugacy is taken in a Levi. -/
def ToralRegular (X : ToralPoint D K) : Prop := ∀ i, X (D.datum.root i) ≠ 0

/-- The leading vector after identifying the depth `r` graded line with `k`. -/
def ToralLeading (P : GradedField K k) (X : ToralPoint D K) (r : ℚ)
    (Z : ToralPoint D k) : Prop :=
  Z ≠ 0 ∧ ∀ χ, ∃ h : X χ ∈ P.piece r, P.reduce r ⟨X χ, h⟩ = Z χ

/-- Roots still vanishing after reading a new leading vector. -/
def remainingRoots (S : Set D.I) (Z : ToralPoint D k) : Set D.I :=
  {i ∈ S | Z (D.datum.root i) = 0}

/-- The difference is central for `S`, and `Y` belongs to the derived toral space
specified by the saturated annihilator in the character lattice. -/
def ToralProjection (S : Set D.I) (X Y : ToralPoint D K) : Prop :=
  (∀ i ∈ S, X (D.datum.root i) = Y (D.datum.root i)) ∧
  ∀ χ : D.X, (∀ i ∈ S, D.datum.reflection i χ = χ) → Y χ = 0

/-- Graph of the successive leading term algorithm with active root set `S`.
The empty list must exhaust both the residual vector and the roots. -/
def ToralSteps (P : GradedField K k) : Set D.I → ToralPoint D K → ToralLabel D k → Prop
  | S, X, [] => X = 0 ∧ S = ∅
  | S, X, (r, Z) :: l => ToralLeading P X r Z ∧
      ∃ Y, ToralProjection (remainingRoots S Z) X Y ∧ ToralSteps P (remainingRoots S Z) Y l

/-- The unquotiented label of a regular vector in Waldspurger §7.1. -/
def HasToralLabel (P : GradedField K k) (X : ToralPoint D K) (l : ToralLabel D k) : Prop :=
  ToralRegular X ∧ ToralSteps P Set.univ X l

/-- Invert both character indices and two in a coefficient field. -/
def ToralUnits (ψ : Isogeny A B) (R : Type*) [Field R] : Prop :=
  IsUnit (firstIndex ψ : R) ∧ IsUnit (secondIndex ψ : R) ∧ IsUnit (2 : R)

/-- The toral Lie comparison dual to the pair's character pullback. -/
def toralTransport (ψ : Isogeny A B) (R : Type*) [Field R] (h : ToralUnits ψ R) :
    ToralPoint A R ≃ₗ[R] ToralPoint B R :=
  let e := (characterComparison ψ R h.1 h.2.1).exists.choose
  (LinearMap.liftBaseChangeEquiv R).trans
    ((LinearEquiv.congrLeft R R e.symm).trans (LinearMap.liftBaseChangeEquiv R).symm)

/-- Transport each leading vector in its own depth. -/
def transportLabel (ψ : Isogeny A B) (h : ToralUnits ψ k) (l : ToralLabel A k) :
    ToralLabel B k := l.map (Prod.map id (toralTransport ψ k h))

/-- Transport the actual recursive graph before taking orbits or fixed points. -/
def PairedToralLabelStatement {A B : BasedDatum} (ψ : Isogeny A B)
    {K k : Type*} [Field K] [Field k] (P : GradedField K k)
    (hK : ToralUnits ψ K) (hk : ToralUnits ψ k) : Prop :=
  ∀ X : ToralPoint A K,
    (ToralRegular X ↔ ToralRegular (toralTransport ψ K hK X)) ∧
    ∀ l : ToralLabel A k, HasToralLabel P X l ↔
      HasToralLabel P (toralTransport ψ K hK X) (transportLabel ψ hk l)

end Langlands.Endoscopy.Weighted
