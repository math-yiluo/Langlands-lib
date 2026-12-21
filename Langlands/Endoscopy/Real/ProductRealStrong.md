# Recovering an occurrence from a strongly regular character formula

`Cartan.StrongFormula P ψ Θ c` isolates the form of the quotient identity
in Kaletha–Mezo, arXiv:2605.06922v1, Corollary 4.4.5, p. 21. It tests only
strongly regular Cartan points in the norm-one group, using the Library's
`IsStronglyRegular`. It allows the scalar $c$ and base character $\psi$
to be specified independently. In the corollary the scalar is $(-1)^{q(G)}$
and the character has differential $d\tau-\rho$ for the positive system
determined by $d\tau$. This is a predicate on functions, with no assertion
of the corollary for a particular representation.

For an elliptic Cartan under `IsConnectedRealPoints`,
`strongFormula_iff_expansion` proves equivalence with the alternating
expansion for the genuine lift of a continuous $\psi$, assuming continuity
of $\Theta$ on the regular locus. Each root factor is nonzero at regular
points, so the continuous quotient terms remain continuous after inverse
conjugation, and the real Weyl group is finite. On the open regular part of
the Cartan, almost every point has centralizer contained in the Cartan by
`ae_centralizer_le_cartanSubgroup`. Its fixed Lie algebra is the given
Cartan algebra by `eq_fixedSubalgebra_of_mem_cartanSubgroup`. This gives
strong regularity almost everywhere on that open set. Haar measure is
positive on nonempty open sets, so equality there extends by continuity.
`quotient_iff_expansion` now applies.

For a compact Cartan, `StrongFormula.occurs` takes a discrete series modulo
the split component with regular character function $\Theta$, a strongly
regular formula with $c\ne 0$ and a regular differential of the lift.
`noNegative` rules out stabilizers of negative imaginary signature.
The Library's `exists_rhoCoverCoefficient_of_weylAlternatingExpansion`
then gives a nonzero coefficient at this genuine character. Together with
the given series and trace hypotheses this is `DiscreteOccurrence`.
