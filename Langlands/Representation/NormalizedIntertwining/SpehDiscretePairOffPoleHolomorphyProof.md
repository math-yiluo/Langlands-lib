# Off-pole holomorphy for a Speh block and a square-integrable block

`spehDiscretePairOffPoleHolomorphy` proves
`SpehDiscretePairOffPoleHolomorphyStatement`. It is the regularity assertion
outside \(1\le k\le\min(\ell,\ell')\) in Mœglin–Waldspurger §I.6.2 (i),
printed p. 620, with the discrete-pair calculation of §I.4, pp. 611–612.
The proof uses the lowest-exponent split of §I.6.3, p. 623.
[Mœglin–Waldspurger](https://www.numdam.org/articles/10.24033/asens.1595/)

For the square-integrable pair write \(z=s_0-s_1\), and write \(t,t'\)
for the segment half-lengths. The proof uses the cut denominator of
`DiscretePairPrescribedDenominator` and the L-polynomial estimates of
`DiscretePairSpehGapsLPolynomial`. In both ranges
\(\operatorname{Re} z=-|t-t'|\) and
\(\operatorname{Re} z<-(1+t+t')\), the L-polynomial at \(q^{-(1+z)}\)
is nonzero. A root of the cut polynomial must come from a grade with
nonnegative index, which excludes a root in the second range. In the first
range the matching imaginary twist gives a zero of the L-polynomial at
\(q^{-z}\). The cut root is simple, so its linear factor divides both
polynomials and can be cancelled in the normalized presentation. At a
point where the cut polynomial is nonzero, the common factor is taken
to be one.

When \(k=0\), the length-one Speh comparisons identify the two blocks
with the supplied square-integrable representations. The point has gap
\(\operatorname{Re} z=-|t-t'|\). When \(k>\min(\ell,\ell')\), the proof
embeds the length-\(k+1\) Speh block into the induction of the last
single block and the length-\(k\) Speh block. Their parameter shifts
are \(-k/2\) and \(1/2\), respectively. The single-block transposition
has real gap less than \(-(1+t+t')\), and the shifted point for the
shorter Speh block satisfies the given induction hypothesis.
`isNormalizedHolomorphicAt_of_firstBlockEmbedding` combines the regular
presentations through the length-additive composition and the product
identity for pair factors, then descends through the embedding to the
original transposition.
