# Square-integrable Langlands data from complex twists

Module `Langlands.Representation.NormalizedIntertwining.QuotientImageDatum`.

## Declarations

- `QuotientImage.unitaryTwistForm` equips a twist by a character of absolute value one with
  the original invariant positive definite Hermitian form (`InvariantPositiveForm`).
  Invariance follows from `⟨χ(g)ρ(g)v, χ(g)ρ(g)w⟩ = |χ(g)|²⟨v, w⟩`.
- `QuotientImage.norm_determinantComplexPower_imaginary` shows that `|det|^{it}` has absolute value
  one (`determinantComplexPower_apply`, `Complex.norm_cpow_eq_rpow_re_of_pos`).
- `QuotientImage.realPowerTwist_twist_determinantComplexPower` shows that removing `|det|^{Re s}`
  from the twist by `|det|^s` leaves the twist by `|det|^{i Im s}`.
- `QuotientImage.squareIntegrableDatum T δ hδ s hs` packages the twists `δ_i ⊗ |det|^{s_i}`
  (`NormalizedIntertwining.twistedBlocks`) as a `SquareIntegrableLanglandsDatum` with
  exponents `Re(s_1) ≥ ⋯ ≥ Re(s_r)`. Removing `|det|^{Re s_i}` leaves the
  unitary twist `δ_i ⊗ |det|^{i Im s_i}`, which is square-integrable by
  `isSquareIntegrableModCenter_unitaryTwist`. The unitary exponent data carry the form of
  `unitaryTwistForm`.
- `squareIntegrableDatum_induced` and `squareIntegrableDatum_exponent` identify the induced
  representation with `induced T B δ s` and the exponents with `Re(s_i)` by definition.

## Provenance

The datum models `I(δ, s)` as a product of essentially square-integrable representations,
as in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.2.
