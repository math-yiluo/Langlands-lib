import Langlands.Endoscopy.Classification.LateHeckeFibre
import Langlands.Endoscopy.GlobalPacket.Unitary

/-! # Discrete linear parameters for a fixed simple target -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open Langlands.Global Langlands.Automorphic Langlands.Stabilization.Global

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet Parameter.GlobalGL Classification.Late
universe u

/-- The GL field, involution and embedding are fixed across the whole family.
The ordinary constructors are named for the group on the automorphic side. -/
inductive Target (F : Type) [Field F] [NumberField F] (N : ℕ) :
    (E : Type) → [Field E] → [NumberField E] → [Algebra F E] → (E ≃+* E) → Type 1 where
  | oddSO (even : Even N) : Target F N F (.refl F)
  | sp (odd : Odd N) (η : HeckeCharacter F) (quad : η ^ 2 = 1) : Target F N F (.refl F)
  | evenSO (even : Even N) (η : HeckeCharacter F) (quad : η ^ 2 = 1)
      (plane : N = 2 → η ≠ 1) : Target F N F (.refl F)
  | mok {E : Type} [Field E] [NumberField E] [Algebra F E] (d : Unitary.Datum F E) :
      Target F N E d.conj.toRingEquiv

variable {F : Type} [Field F] [NumberField F] {N : ℕ}
  {E : Type} [Field E] [NumberField E] [Algebra F E] {c : E ≃+* E}

namespace Target

def parity (T : Target F N E c) : ℂ := by
  cases T with
  | oddSO => exact -1
  | sp | evenSO => exact 1
  | mok d => exact d.parity N

def determinant (T : Target F N E c) : Option (HeckeCharacter E) := by
  cases T with
  | oddSO | mok => exact none
  | sp _ η _ | evenSO _ η _ _ => exact some η

def outer : Target F N E c → Bool
  | .evenSO .. => true
  | _ => false

def connected : Target F N E c → Bool
  | .sp .. | .evenSO .. => true
  | _ => false

variable [CompactSpace (AdeleQuotient E)]

/-- Type of each tensor product and the determinant of the entire orthogonal sum. -/
def Fits (T : Target F N E c) (seed : ∀ m, FixedClass c m → ℂ)
    (s : Finset (Block (FixedClass c))) : Prop :=
  (∀ i : s, seed i.val.m i.val.label * (-1) ^ ((i.val.n : ℕ) - 1) = T.parity) ∧
  ∀ η, T.determinant = some η → ∃ ω : s → HeckeCharacter E,
    (∀ i, ∃ R : CuspidalOperatorRealization E (i.val.m.val - 1),
      R.isoClass = i.val.label.val ∧ R.realization.HasCentralCharacter (ω i)) ∧
    ∏ i, (ω i) ^ (i.val.n : ℕ) = η

/-- Orbit multiplicity on the discrete range, before cutting by a character. -/
def multiplicity (T : Target F N E c) (s : Blocks c) : ℕ :=
  if T.outer ∧ ∀ i : s.Index, Even i.val.degree then 2 else 1

end Target

variable [CompactSpace (AdeleQuotient E)] {A : CuspidalData.{u}}

/-- The cuspidal type function is a seed classification input. The embedding
records the chosen realization of the fixed classes in the ambient GL labels. -/
structure Source (T : Target F N E c) (A : CuspidalData.{u}) where
  j : CuspidalEmbedding c A
  seed : ∀ m, FixedClass c m → ℂ
  sign : ∀ m μ, seed m μ = 1 ∨ seed m μ = -1

namespace Source
variable {T : Target F N E c} (S : Source T A) (ψ : LinearParameters A N)

/-- One and the same embedded GL parameter, with its arithmetic block indices. -/
structure Presentation where
  blocks : Blocks c
  degree_eq : degree blocks.sum = N
  parameter_eq : S.j.parameter blocks degree_eq = ψ
  fits : T.Fits S.seed blocks.support

def Admissible : Prop := Nonempty (S.Presentation ψ)

/-- Peel off nonempty GL data with their duals. The residual sum can be empty. -/
def Proper : Prop :=
  ¬ Elliptic A ψ.val.val ∧ ∃ (t : FormalSum A.Class) (s : Finset (Block (FixedClass c))),
    t ≠ 0 ∧ ψ.val.val = s.val.map S.j.block + (t + dual A t) ∧ T.Fits S.seed s

def Absent : Prop := ¬ S.Admissible ψ ∧ ¬ S.Proper ψ

end Source

/-- Partition the ambient self-dual sums and identify the arithmetic presentation
on the discrete branch. A proper presentation requires a nonempty paired part. -/
def DiscreteRangeStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {N : ℕ}
    {E : Type} [Field E] [NumberField E] [Algebra F E] {c : E ≃+* E}
    [CompactSpace (AdeleQuotient E)] {A : CuspidalData.{u}}
    {T : Target F N E c} (S : Source T A) (ψ : LinearParameters A N),
    (S.Admissible ψ → Elliptic A ψ.val.val) ∧
    Subsingleton (S.Presentation ψ) ∧
    (S.Admissible ψ ∨ S.Proper ψ ∨ S.Absent ψ) ∧
    (S.Proper ψ → ¬ S.Admissible ψ) ∧
    (∀ a : S.Presentation ψ, 0 < T.multiplicity a.blocks) ∧
    (∀ b, b ::ₘ {b} ≤ ψ.val.val → ¬ S.Admissible ψ) ∧
    (∀ b ∈ ψ.val.val, dualBlock A b ≠ b → ¬ S.Admissible ψ)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
