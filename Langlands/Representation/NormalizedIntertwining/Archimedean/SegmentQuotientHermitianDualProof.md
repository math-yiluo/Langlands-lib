# Hermitian duality of segment quotients

`segmentQuotientHermitianDual` proves `SegmentQuotientHermitianDualStatement`
over \(\mathbb R\) and \(\mathbb C\). For a discrete series block \(\delta\),
the quotients of the segments \([a,a+k]\) and \([-a-k,-a]\) admit an invariant
Hermitian pairing with trivial kernels on both sides. Reflection is the
parameter operation in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*
(1989), §I.9, proof of the Proposition, step (4), printed p. 638, applied to
the segment quotients of §I.5, p. 612.

The induction of the repeated block \(\delta\) at \(a+k,a+k-1,\ldots,a\)
has strictly decreasing exponents. `strictLanglandsQuotientImage` gives a
regular normalized reversal at these exponents, with proper kernel and
hence nonzero value. The discrete series block has an invariant pairing
with itself from its tempered realization. With that pairing,
`segmentQuotientPairing_of_reverseMap` transposes the reversal between the
reflected inductions and descends the induced pairing through the two
quotient maps using `reverseInducedKernel`. The same argument applies with
the real and complex compact factors.
