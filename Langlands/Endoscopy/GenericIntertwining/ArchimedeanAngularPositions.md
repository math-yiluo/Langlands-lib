# Polar coordinates of a single affine position

A `Position` records a real sign or an absolute angular weight together
with the slope and offset of a complex affine argument. The lemmas in
`SmoothModel.Wall.Position` compute this record for a single block.

For a real character, the value at \(-1\) is \((-1)^e\) for its parity
\(e\in\{0,1\}\). These two values are distinct, giving `parity_of_value`.
For a complex character, the values \(z^k\) for all \(|z|=1\) determine
the integer weight \(k\) by `CompactGrade.weight_eq`. The radial power
is one in both tests, so `weight_of_values` and `parity_of_value` allow
arbitrary exponents.

Suppose now that the character has exponent zero. For positive integral
degree \(n\) and any \(a,s\in\mathbb C\), `sign_expansion` gives a
singleton `Expansion` of `signSpectrum` with sign \(e\), slope \(na\)
and offset \(ns\) under the stated sign test. `angular_expansion` gives
the corresponding expansion of `angularSpectrum` with weight \(|k|\)
under the circle test. Apply `Term.direct` or `Term.complex` to the one
block, use `Expansion.cons` with empty tail and substitute the compact
value computation. These are identities of lists. A nonzero slope is
needed separately for passage to the punctured density identity.

For a general complex character \(\chi\), `RelativeGrading.radialUnit`
uses the positive unit \(\exp t\) for real \(t\). The polar formula gives
\[
  \chi(\exp t)=\exp(2t\,\chi.\mathrm{exponent}).
\]
Thus `exponent_eq_iff` identifies \(\chi.\mathrm{exponent}=s\) with
agreement with \(\exp(2ts)\) for every real \(t\). The reverse implication
compares derivatives at zero, as in `ArchimedeanRadialCharacter`.

Fix a standard classical Levi \(L\) with full split centre, a fitting
split twist and a weight path \(P\) with `P.P₁ ⊆ positiveWeights L`.
Let a positive absolute coroot \(\alpha\) restrict into `P.P₁`. Assume a
bounded parameter with the corresponding singleton model equality for a
character of exponent of real part zero. `complex_offset` tests that the
exponent equals \(s\) by requiring `rootValue` at \(\exp t\) to equal
\(\exp(2ts)\) for every \(t\), with trivial complex component. For the
real component `component`, `real_offset` gives the same criterion on
`RealWeil.ofComplex` of those units. These follow by the determinant
formulas of `ArchimedeanSplitCharacter` and, over the real field, by
complex restriction of the character along the complex norm.
