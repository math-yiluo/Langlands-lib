import Langlands.Automorphic.LocalDeterminantCharacter
import Langlands.Automorphic.CuspidalOperatorRealization

/-! # Uniformizer values and equality of cuspidal operator realizations -/

noncomputable section

universe u

namespace Langlands.Global.Harris.DescentPairPole

/-- The uniformizer value of `χ^n` is the `n`-th power of that of `χ`. -/
theorem finiteUniformizerValue_pow {F : Type*} [Field F] [NumberField F] (χ : HeckeCharacter F)
    (n : ℕ) (v : FinitePlace F) :
    (χ ^ n).finiteUniformizerValue v = χ.finiteUniformizerValue v ^ n := by
  change (χ ^ n) _ = (χ _) ^ n
  rw [ContinuousMonoidHom.pow_apply]

end Langlands.Global.Harris.DescentPairPole

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Automorphic

/-- Two cuspidal operator realizations with the same underlying realization are equal. -/
theorem cuspidalOperatorRealization_eq_of_realization_eq (L : Type u) [Field L] [NumberField L]
    [CompactSpace (AdeleQuotient L)] {r : ℕ} {X Y : CuspidalOperatorRealization L r}
    (h : X.realization = Y.realization) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

end Langlands.TraceFormula
