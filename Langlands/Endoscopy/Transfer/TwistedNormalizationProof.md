# Proof of twisted normalization in the matching identity

`Langlands.Endoscopy.Transfer.twistedNormalization` proves [TwistedNormalizationStatement](TwistedNormalization.md) directly from the two relative products and the orbital integral formulas.

`NormData.nonzero` makes the twist multiplier $d$ nonzero. Multiply the absolute factor $a$ by $e/d$ to build the simultaneous transfer factor. This constant cancels from its ratio, and multiplication by it commutes with zero extension, preserving the character law. Since `rawFactor A` is $d$ times the zero extension of `A.Δ` times $\Delta_{IV}$, the factor $d$ cancels the denominator of $e/d$, so `rawFactor A` equals `coefficient N E a e`.

For an arbitrary simultaneous factor `A`, both discriminants are nonzero by `Source.discriminant_ne_zero` and `Auxiliary.discriminant_ne_zero`. Thus the raw coefficient is nonzero precisely on the matching locus. On two matches the twist multiplier cancels and the quotient is the bifactor ratio times the quotient of the discriminant factors. Cancelling the latter in the complex units identifies the `IsRaw` quotient equation with `RelativeAgreement`.

When the matching locus has a point, take $c$ to be the quotient of the two raw factors there. The common relative formula gives proportionality on every match by cross multiplication. Both coefficients vanish off the locus. When the locus is empty, take $c=1$.

Each auxiliary quotient integral commutes with multiplication by $c$, as does its finite sum. The scaled coefficient also contributes $c$ to the whole source sum. Cancel this common nonzero number, keeping the measure and transversal requirements unchanged. Multiplication by $c^{-1}$ on auxiliary tests gives the reverse implication for existence.
