# Opposite characters in the wall product

This calculation for the common-Levi part of the decomposition in
AGIKMS v3 Appendix A.6, p. 151, uses the
opposite-weight determinant identity from the proof of Lemma A.6.1
(Tate, *Number theoretic background*, §3.6, (3.6.8)). It gives a scalar
input to the comparison of unnormalized maps in Theorem 1.8.1.

`Conventions.opposite` changes \(\psi\) to \(x\mapsto\psi(-x)\) and retains
the self-dual measure. For continuous Weil–Deligne pairs \(A^\vee\simeq B\)
over the same intermediate field, `gamma_opposite_character` proves

\[
 \gamma(s,A,\psi)\gamma(-s,B,\psi^{-1})r_B(-s)r_A(s)=1
\]

on the punctured germ at zero. Both common-Levi factors use the original
conventions. In the Weyl operator of §1.7 the translation multiplier
cancels their half-shifted epsilon values, as explained in `OppositeGamma`.
In `gamma_pair` the remaining epsilon values have arguments
\(1/2+s\) and \(1/2-s\). Applying `weilDeligneProduct` in reverse order
identifies their product with \(\det B(\omega)\) for any reciprocity lift
of \(-1\). The grade-one case of `GradedPair.grade_opposite` gives the
same determinant in the reverse gamma factor. Its square is one by
`determinant_sq_of_neg_one`, independently of the order of the lift.

`WeylWeights.wallGamma` multiplies gamma factors for the weights of the
first nilradical missing from the second, at the actual block exponents.
Assume negation identifies these differences in opposite orders and the
negative weight pairs are equivalent to the duals. If each separating
weight has nonzero slope, multiplication by that slope preserves the
punctured filter at zero. Taking a finite intersection of these germs
and reindexing by negation proves `wallGamma_product`. Its three factors
are the forward gamma product scaled by \(c\), the opposite-character
reverse product scaled by \(c^{-1}\), and the unnormalized composition
scalar `wallProduct`.

The identity concerns scalars. Applications must identify the actual
local coefficients for the chosen representatives and functionals with
these two formulas, including the indicated scales. No change of a
Whittaker functional follows from changing the character in a gamma factor.
