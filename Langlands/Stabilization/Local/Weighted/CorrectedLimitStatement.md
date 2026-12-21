# Preserving the exponent in the comparison of weighted limits

`CorrectedLimitComparison` isolates the convergence argument in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.9(4)–(6), pp. 210–211. The field is nonarchimedean local of characteristic
zero. The perturbation $t$ tends to one in the split torus off the rational
walls of both root sets. The data for a fixed test function, element and
measures have the numerical interpretation in `CorrectedLimit`.

Let $T,U$ denote the scaled and ordinary centralizer roots. Require the
rational characters of their nonzero restrictions to be nonzero and compatible
with positive rational scaling. The coefficient sums for $\rho$ on $T$ and
$\tau$ on $U$ must agree on each positive rational ray before restriction.
These hypotheses allow `TwistedCorrectionRegularity` to replace the quotient
family $c(t)$ by `twistedComparisonAtOne` near one.

Two further inputs concern the Levi subgroups and the ordinary integrals.

1. The product formula in the proof of (4) holds eventually for every Levi.
   With $[\cdot]_L$ as in `CorrectedLimit`, it reads
   $[r(t)]_L=\sum_{K\ge L}[c(t)]_K w(t,K,L)$ for the scaled family $r$.
2. The estimate of II.1.7(12) holds separately for each $K$, with a common
   exponent $s>0$ and possibly different positive constants. The error between
   $J_0(K)$ and `inducedSum` is eventually at most $C_K d(t)^s$, where $d$
   is eventually nonnegative and tends to zero.

Interchanging the two finite sums explains why the same exponent works in
(6). The outer coefficients become constant and the inner sums are exactly
those of the second hypothesis. The statement asserts nontriviality of the
filter, convergence to `inducedComparison` as in (5), equality of the
`correctedLimit` with that value, and the resulting estimate. It gives a
conditional deduction for any such numerical inputs. In particular the
ordinary estimate and the product formula require separate justification in
a group application.
