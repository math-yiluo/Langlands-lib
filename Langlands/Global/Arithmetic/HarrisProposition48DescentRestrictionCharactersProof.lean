import Langlands.Global.Arithmetic.HarrisProposition48DescentRestrictionCharactersCore

/-!
# Proof of the restriction to the characters in the Proposition 4.8 descent

Henniart (2001), §5.10, first part: `proposition48DescentRestrictionCharacters` proves
`Proposition48DescentRestrictionCharactersStatement`. The twisting character `ψ` of the
statement has finite order, so it is algebraic (`isAlgebraic_of_hasFiniteOrder`, over the
totally complex field `E`), and `proposition48DescentRestrictionCharacters_of_isAlgebraic`
applies.
-/

noncomputable section

set_option autoImplicit false

universe uF uV

namespace Langlands.Global.Harris

/-- Henniart (2001), §5.10, first part: the restriction of the `ℓ`-adic representation of
the finite-order twist `T₀ = S₀ ⊗ (ψ ∘ det)` to the `a` characters `η^{i_k}`. -/
theorem proposition48DescentRestrictionCharacters :
    Proposition48DescentRestrictionCharactersStatement.{uF, uV} := by
  intro Q D hvalid _hspaced hprime hsingle _ r S _hr _hunit _hcsd hmack _hstable η hη S₀ T₀ ψ
    hbc hfin hdet _hcsd₀ _hreg₀ hR
  let : CompactSpace (AdeleQuotient D) := compactSpace_adeleQuotient D
  exact proposition48DescentRestrictionCharacters_of_isAlgebraic Q D hvalid hprime hsingle r S
    hmack η hη S₀ T₀ ψ hbc hdet (isAlgebraic_of_hasFiniteOrder hfin) hR

end Langlands.Global.Harris
