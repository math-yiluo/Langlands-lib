# The tempered bound from constant terms and the elliptic weight estimate

`RegularOrbitalIntegralTemperedReductionStatement` is a conditional implication
for every real reductive group $R$. It deduces the regular orbital integral
tempered bound from three statements.

* `RegularOrbitalConstantTermStatement R` identifies the regular orbital
  integral of a nonnegative compactly supported continuous function with a
  scalar multiple of a conjugation integral of the averaged constant term.
* `ConstantTermContinuityStatement` controls Schwartz seminorms on the Levi
  by finite sums of ambient Schwartz seminorms.
* `EllipticOrbitalWeightStatement` is assumed for the Levi group of every
  parabolic pair of $R$.

This implication isolates the estimate obtained from the parabolic reduction
of Wallach, *Real Reductive Groups I*, §§7.2.1 and 7.4.4. At the elliptic
regular element in the Levi group a single order-zero seminorm with a suitable
weight suffices for the conjugation integral. One can choose the resulting
finite list of ambient seminorms before choosing orbital measures.
