# Injectivity at equal real exponents for complex singleton induction

`ComplexSingletonAdjacentInjectivityAtEqualExponents` concerns irreducible admissible tempered \(\mathrm{GL}_1(\mathbb C)\) blocks and the transposition exchanging \(i\) and \(j=i+1\). For each \(a\in\mathbb C^\times\), every regular normalized value for \(\psi_a\) is injective when all real spectral exponents are equal. In rank two, equality of the real parts at the inverted coordinates gives this hypothesis.

The character data of a tempered singleton block have real exponent zero. Consequently the twisted standard list of the source induction has equal real exponents, and `complexTemperedStandardIrreducible` gives its irreducibility. `exists_complexInducedEquiv` identifies this standard module with the source of the exchange. Composing that equivalence with the normalized value gives a nonzero intertwiner by `complexSingletonAdjacentNonvanishing`. Its kernel is invariant, so irreducibility makes it zero.
