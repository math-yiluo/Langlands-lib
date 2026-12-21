# Real Weyl transport and signed spectra

`Frame.SpectralParameter` compares a genuine character $\tau$ for a positive
system $Q$ with the spectrum of a real standard class $x$ in a fixed frame
for $P$. It requires a differential of $\tau$ whose translate by some
**real** Weyl element is `Frame.weightForm e`, with `SignedSpectrum x e`.
It also requires a connected Cartan or agreement on canonical central lifts
with `Frame.weightLift e`. The latter condition allows the differential to
be used without losing information about components. These tests are
separate from the regular character formula. For a discrete presentation
`spectralParameter_weightLift` checks the tests for the coordinate lift
itself using the identity Weyl element.

The quotient identity in Kaletha–Mezo, arXiv:2605.06922v1, Corollary 4.4.5,
p. 21, motivates the hypothesis `StrongFormula`. For a compact Cartan under
`IsConnectedRealPoints`, `StrongFormula.weyl` precomposes the genuine
character with `rhoCoverWeylMap` for $w$ and multiplies the scalar in the
formula by the imaginary signature of $w$. To see this, cancel the nonzero
Weyl denominator after lifting a strongly regular point and apply
`weylQuotient_mul` to the two formulas. Multiplying the descended base
by the tautological coordinate recovers the original genuine character.
The cover maps compose in reverse order, so the term indexed by $v$ in
the new sum corresponds to $vw$ in the old one. Multiplicativity of the
signature gives the coefficient, and right multiplication permutes the
finite real Weyl group.

`SpectralParameter.occurs` assumes independent frame forms, a discrete
presentation of $x$, a discrete series modulo the split component with
trivial split character, a regular character function and a strongly
regular formula with nonzero scalar for $\tau$. Use the specified real
Weyl element to transport $\tau$. The differential transforms by
`sliceWeylRate` and the canonical central lifts are fixed. Recover a
placement and signs from $e$, compare the base on exponentials and, if
necessary, on central elements, and change from $Q$ to $P$ by `adapt`.
Regularity for arbitrary positions and `StrongFormula.occurs` now give
membership in `Frame.SpectralFamily`. In particular this result assumes
neither that all signed permutations act through the real Weyl group nor
that a formula of this form holds for every tempered representation.
