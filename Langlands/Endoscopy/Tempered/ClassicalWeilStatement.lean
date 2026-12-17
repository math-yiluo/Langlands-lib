import Langlands.Endoscopy.Tempered.WeilTransferStatement

/-! # The explicit classical calculation of AGIKMS Appendix D.5 -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField Theta

/-- Multiplicities of the coefficients `1`, `a`, `a / 2` on the minimal Levi
    Lie algebra after taking the half diagonal. -/
structure CartanLines (F : Type) [Field F] where
  trivial : ℕ
  quadratic : ℕ
  middle : ℕ
  a : Fˣ

namespace CartanLines
variable {F : Type} [Field F]

def split (n : ℕ) : CartanLines F := ⟨n, 0, 0, 1⟩

/-- Even special orthogonal group of dimension `2(m+1)`. -/
def evenSO (m : ℕ) (a : Fˣ) : CartanLines F := ⟨m, 1, 0, a⟩

def unitary (n : ℕ) (a : Fˣ) : CartanLines F := ⟨n / 2, n / 2, n % 2, a⟩

/-- The rank patterns from D.5. A zero-dimensional even orthogonal factor
    contributes the empty split block. -/
inductive Endoscopic : CartanLines F → CartanLines F → CartanLines F → Prop where
  | splitPair (m n : ℕ) : Endoscopic (split (m + n)) (split m) (split n)
  | symplectic (m n : ℕ) (a : Fˣ) : Endoscopic (split (m + n + 1)) (split m) (evenSO n a)
  | orthogonal (m n : ℕ) (a b c : Fˣ) (h : IsSquare (a / (b * c))) :
      Endoscopic (evenSO (m + n + 1) a) (evenSO m b) (evenSO n c)
  | emptyRight (m : ℕ) (a : Fˣ) : Endoscopic (evenSO m a) (evenSO m a) (split 0)
  | emptyLeft (m : ℕ) (a : Fˣ) : Endoscopic (evenSO m a) (split 0) (evenSO m a)
  | unitaryPair (m n : ℕ) (a : Fˣ) :
      Endoscopic (unitary (m + n) a) (unitary m a) (unitary n a)

/-- The last two blocks are the two lines of each of `h` hyperbolic planes. -/
abbrev Coord (C : CartanLines F) (h : ℕ) :=
  Fin C.trivial ⊕ Fin C.quadratic ⊕ Fin C.middle ⊕ Fin h ⊕ Fin h

variable [CharZero F]

def half (a : Fˣ) : Fˣ := a / Units.mk0 (2 : F) two_ne_zero

def weights (C : CartanLines F) (h : ℕ) : C.Coord h → Fˣ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => C.a) (Sum.elim (fun _ => half C.a)
    (Sum.elim (fun _ => 1) (fun _ => -1))))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The expression for the central quadratic epsilon factor on p. 190. -/
def epsilonValue (ψ : UnitaryAdditiveCharacter F) (a : Fˣ) : ℂ :=
  weilIndexOne ψ / weilIndexOne (ψ.scale a)

/-- The evaluated epsilon product on the character lattice. -/
def epsilonProduct (ψ : UnitaryAdditiveCharacter F) (C : CartanLines F) : ℂ :=
  epsilonValue ψ C.a ^ (C.quadratic + C.middle)

/-- The predicted index, without any hyperbolic factors. -/
def gammaProduct (ψ : UnitaryAdditiveCharacter F) (C : CartanLines F) : ℂ :=
  weilIndexOne ψ ^ C.trivial * weilIndexOne (ψ.scale C.a) ^ C.quadratic *
    weilIndexOne (ψ.scale (half C.a)) ^ C.middle

end CartanLines

open CartanLines

/-- Evaluation on diagonal presentations of both half diagonals, with the
    explicit p. 190 formula for each quadratic epsilon factor. -/
def ClassicalWeilStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F),
    (∀ a : Fˣ, epsilonValue ψ a ^ 2 = ((hilbertSymbol F a (-1) : ℤ) : ℂ) ∧
      epsilonValue ψ (CartanLines.half a) ^ 2 = epsilonValue ψ a ^ 2) ∧
    ∀ (C C₁ C₂ : CartanLines F), Endoscopic C C₁ C₂ →
    ∀ (h h₁ h₂ : ℕ) {V V' : Type}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] [TopologicalSpace V']
    [IsModuleTopology F V']
    (β : LinearMap.BilinForm F V) (β' : LinearMap.BilinForm F V')
    (e : V ≃ₜ+ (C.Coord h → F)) (e' : V' ≃ₜ+ ((C₁.Coord h₁ ⊕ C₂.Coord h₂) → F)),
    (∀ x, β x x / 2 = ∑ i, (C.weights h i : F) * e x i ^ 2) →
    (∀ x, β' x x / 2 = ∑ i, (Sum.elim (C₁.weights h₁) (C₂.weights h₂) i : Fˣ).val *
      e' x i ^ 2) →
    weilIndex (halfDiagonal ψ β) = gammaProduct ψ C ∧
    weilIndex (halfDiagonal ψ β') = gammaProduct ψ C₁ * gammaProduct ψ C₂ ∧
    fourierTransferFactor ψ β β' *
      (epsilonProduct ψ C / (epsilonProduct ψ C₁ * epsilonProduct ψ C₂)) = 1

end Langlands.Endoscopy.Tempered
