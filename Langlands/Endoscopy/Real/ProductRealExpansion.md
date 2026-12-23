# From discrete occurrence to a nonzero compact Cartan formula

`SeriesFormula` bundles the discrete series condition modulo the split component, a regular character function $\Theta$, a genuine rho-cover character $\tau$, and the strongly regular character formula for its descent with scalar $c\ne 0$. The split character may be arbitrary in this definition.

Assume `IsConnectedRealPoints`, a compact Cartan, and Haar measure on the norm-one subgroup. Part (a) of `discreteSeriesCartanCharacter` gives the Weyl alternating expansion of a regular character function in any positive system $Q$. Lifting the descent of $\tau$ recovers $\tau$ by cancellation in the second coordinate. Thus `strongFormula_iff_expansion` gives `exists_strongFormula`, initially with unrestricted scalar.

Suppose a continuous character $\eta$ has a nonzero coefficient in the numerator for a possibly different positive system $P$. `seriesFormula_of_coefficient` transfers this coefficient to $Q$ with its sign. If $c$ were zero then every summand of `orbitCoefficients` would vanish, contrary to the transferred coefficient and `StrongFormula.coefficient_iff`. The same coefficient gives a real Weyl translate of $\tau$ equal to the pullback of $\eta$.

For the trivial split character and a monomial in a frame, `Frame.seriesFormula_of_occurrence` keeps that monomial's exponent under the transfer. If the exponent belongs to the oriented spectrum of a section, the Weyl translate witnesses `Frame.EllipticParameter` by `ellipticParameter_of_oriented`. This proves `Frame.OrientedFamily.expansion` without an extra character formula assumption.

For a section matching a discrete sum and a frame with linearly independent forms, `Frame.orientedFamily_iff_expansion` also proves the converse by `ellipticParameter_iff_family` in `ProductRealRecovery`. The right side quantifies over the formula, its scalar and genuine parameter for the given representation. This identifies an occurrence condition with an elliptic factorization in the character formula. It does not identify either condition with membership in a specified Langlands packet.
