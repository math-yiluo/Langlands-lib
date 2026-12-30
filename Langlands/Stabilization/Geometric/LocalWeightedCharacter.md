# The two terms of the ordinary local formula

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 27–29, evaluates (3.1) at a distribution of prescribed central
character. This module gives a sufficient condition for both individual
terms to act on the image `characterGeom H.ordinary`. In the notation
of `LocalSourceCharacterValues`, `Realizes.ordinary_lift` already computes
the difference on one common lift.

## Hypotheses

Use the compatible centres of `SourceCentre.Inclusion`, the source
parameter and height data, and the invariant recursion `InvariantInputs`
of `Local.Weighted.LocalRows`. `RecursionTranslation` requires central
translation in the leading distribution $J$ and in each proper Levi
term $I^R_M(\,\cdot\,,\phi_R(f))$. More precisely, translating a geometric
argument by the transpose of pullback by $z$ must give the value on the
original argument with $f$ pulled back by the corresponding ambient
central element. These hypotheses concern compact test representatives,
with the measures used by `CentralTranslation.invariantMap`. They include
singular arguments. They are inputs to the result. The comparison with
the endoscopic term also assumes `Realizes` for the ordinary difference
on `zeroTests T`, as in `LocalSourceConstruction`.

## Descent

`RecursionTranslation.translates` uses `localRowsLaws` to subtract the
proper Levi terms on compact representatives. This proves
`TranslatesGeometric` for the invariant integral on the orbital quotient.
There is no requirement on the arbitrary extension of the integral off
the geometric subspace.

For an argument supported over one parameter, `twist_height` identifies
the height of its normalized translate whenever that translate is nonzero.
Indeed, `twist_cut` shows that restriction to the shifted height fixes
the translated distribution. Restriction at any other height than the
one assigned by the parameter kills it. This argument uses the height
of a singular distribution without imposing a formula for the height
of every nonregular point. `twist_slice` transports the corresponding
ambient input by the Levi inclusion. The character factor in the
normalized pullback cancels the factor on the central test.

`TranslatesGeometric.invariant` now follows by `projected_fibre`, including
the case of a zero translate. Applying `TwistInvariant.ker_le` at each
fixed input proves descent for the invariant term. Since the difference
also kills the projection kernel, `Realizes.endoscopic_ker` gives
descent for the endoscopic term on `zeroTests T`.

`characterIntegral` takes the quotient by this kernel for each term.
`Realizes.ordinary_character` gives (3.1) on the projection image and
`Realizes.ordinary_two_lifts` computes it using arbitrary, independently
chosen geometric lifts of the same character distribution. In particular
one can evaluate the resulting identity on any basis of this image.
