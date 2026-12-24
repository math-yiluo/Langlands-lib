# The twisted character of `Î_{ψ₀}` from the signed extension and the terminal sign

This module proves `MixedHatTraceReductionStatement` (module
`Langlands.Endoscopy.CoTempered.MixedIrreducibleSign`) as the theorem
`mixedHatTraceReduction`, together with two auxiliary facts. The argument is the step of
the proof of Proposition 4.5.2 in Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504v3, printed pp. 94–96), where Proposition 4.5.1 enters through
`β(ψ₀) = (-1)^{r(ψ₀)}`.

## Auxiliary facts

- `MixedOperators.exists_isSelfDual F E` gives, for a finite extension `E` of a `p`-adic
  field `F`, an additive character `ψ : AdditiveCharacter F E` and a Haar measure
  `μ : HaarMeasure F E` with `CommonClosureSpectral.IsSelfDual F E ψ μ`. It applies
  `HarmonicAnalysis.padicUnitaryAdditiveCharacterExists` and
  `HarmonicAnalysis.padicSelfDualMeasureExists` to `E.asPadicField` with the field data
  `fieldData F E`.
- `MixedOperators.sign_mul_sign lift X` is `MixedCross.sign lift X * MixedCross.sign lift X = 1`:
  the sign is `(-1)^n` and `(-1)^n * (-1)^n = ((-1) * (-1))^n = 1`.

## The proof of `mixedHatTraceReduction`

Assume `MixedSignedSingleStatement`, `ArthurRowStatement` and
`MixedIrreducibleSignStatement`, and take the binders of `MixedHatTraceStatement`.

1. `exists_isSelfDual` gives `ψ`, `μ` with self-duality, which
   `MixedSignedSingleStatement` needs and `MixedHatTraceStatement` does not supply.
2. `ArthurRowStatement` gives an Arthur row `src` of `X`, from the parities of the members
   and the positivity of `∑ j, d j` (a sum of positive terms over the nonempty `Fin 1`).
3. `MixedIrreducibleSignStatement` gives `TerminalSign` of the twisted Aubert complex of
   `src` on `(tgt.rep, tgt.action)` with scalar `r = MixedCross.sign lift X`.
4. `MixedSignedSingleStatement`, applied with this terminal sign, gives an extension
   `ext` (an injection `ext.j : sub.rep → Î₀`, a surjection `ext.q : Î₀ → tgt.rep`,
   exact in the middle) and a `MixedOperators.Signed` structure `s`: an operator
   `s.signed` on `Î₀` intertwining the pinned twist (`s.twists`), with
   `s.signed ∘ ext.j = ext.j ∘ (r • sub.action)` (`s.sub`) and
   `ext.q ∘ s.signed = (r • tgt.action) ∘ ext.q` (`s.quot`), the quotient scalar being the
   terminal sign `r` of step 3.

The operator for `MixedOperators.TwistedTraceSum` is `M = r • s.signed`.

- *Twisting.* `M (I g x) = r • s.signed (I g x) = r • I (θ g) (s.signed x) = I (θ g) (M x)`
  by `s.twists` and linearity of `I (θ g)`.
- *Distribution.* With the topological and Borel structures on `GL_N(E)` from
  `fieldData F E`, `twistedDistribution_smul` pulls `r` out of the distribution of `M`.
  `BaseChange.twistedDistribution_shortExact`, applied to `ext` with the operators
  `r • sub.action`, `s.signed` and `r • tgt.action` (compatibility by `s.sub` and
  `s.quot`), gives
  `D(s.signed) = D(r • sub.action) + D(r • tgt.action) = r • D(sub.action) + r • D(tgt.action)`.
  Hence `D(M) = (r * r) • (D(sub.action) + D(tgt.action))`, and `r * r = 1` by
  `sign_mul_sign`, which is the identity asserted by `TwistedTraceSum`.
