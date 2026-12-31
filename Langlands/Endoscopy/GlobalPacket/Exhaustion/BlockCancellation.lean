import Langlands.Endoscopy.GlobalPacket.Exhaustion.DiscreteRange

/-! # Central characters and repeated blocks in a sum of two parameters -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical symmDiff
open Langlands.Global Langlands.Automorphic Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

/-- Parities of transported blocks and the determinant character of a direct sum. -/
def Target.ProductTests {F : Type} [Field F] [NumberField F] {E : Type}
    [Field E] [NumberField E] [Algebra F E] {c : E ≃+* E} {N k l : ℕ}
    (T : Target F N E c) (U : Target F k E c) (V : Target F l E c) : Prop :=
  U.parity = T.parity ∧ V.parity = T.parity ∧
  ∀ χ, T.determinant = some χ → ∃ α β, U.determinant = some α ∧
    V.determinant = some β ∧ α * β = χ

/-- The common blocks contribute inverse central characters to the two
factors. The unpaired blocks thus pass the upper determinant test. -/
def BlockCancellationStatement : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)],
  (∀ {r : ℕ} (R S : CuspidalOperatorRealization E r) (α β : HeckeCharacter E),
    S.isoClass.IsContragredientOf R.isoClass → R.realization.HasCentralCharacter α →
    S.realization.HasCentralCharacter β → α * β = 1) ∧
  ∀ {F : Type} [Field F] [NumberField F] [Algebra F E] {c : E ≃+* E} {N k l : ℕ}
    {T : Target F N E c} {U : Target F k E c} {V : Target F l E c},
    T.ProductTests U V →
    ∀ (seed : ∀ m, FixedClass c m → ℂ) (s t : Finset (Block (FixedClass c))),
      U.Fits seed s → V.Fits seed t → T.Fits seed (s ∆ t)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
