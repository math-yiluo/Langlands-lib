# Fourier coefficients of a class character

For each class in the oriented family, `classCharacter` chooses a regular character function valid for every representative. A witnessing occurrence supplies such a function on one representative, and `hasTraceOn_of_continuousLinearEquiv` transports its trace identity to all the others. Values at singular elements are immaterial here.

Assume `IsConnectedRealPoints`, a compact Cartan with positive system, and a Haar measure on the norm-one group. On the regular set of the $\rho$-cover, the product of the Weyl denominator and this character is a finite sum of continuous characters. `classNumerator` gives its coefficients. Existence follows from `DiscreteOccurrence.basedFormula` and `StrongFormula.numerator`. The uniqueness of regular characters on the regular locus and `eq_of_eqOn_rhoCoverCharacterSum` show that any such expansion on any representative gives the same coefficients.

`classNumerator_ne_iff` identifies the nonzero coefficients with `classSupport`. A nonzero coefficient lies on the real Weyl orbit of the genuine parameter in a based formula and is therefore genuine. In the other direction, the expansion witnessing an occurrence gives the coefficient by uniqueness.

When the forms of the frame are linearly independent and the section matches a discrete real sum, the Weyl orbit is free. For a character $\tau$ in the support and real Weyl element $z$, the coefficient at its translate is the coefficient at $\tau$ multiplied by the imaginary signature of $z$. Lean compares the coefficients of the identity and $z$ in a formula based at $\tau$ and uses multiplicativity of the signature. This argument determines relative signs within a support and leaves the normalization across distinct supports open.
