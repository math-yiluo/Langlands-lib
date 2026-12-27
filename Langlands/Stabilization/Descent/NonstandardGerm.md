# Detecting nonstandard matching near zero

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.7, p. 932, use matching near zero of the exponential
pullbacks in the difference (2). `NonstandardGermStatement` gives
a local criterion for a precise version of this matching, using
the parameters of [NonstandardNilpotent](NonstandardNilpotent.md).

Fix a local triple and the normalized orbital integrals of VI.5.6,
p. 698, in the chosen Haar coordinates. Assume `Local.Data` and
`CommonParameter`. On every row all rational orbits on both sides
have the same real parameter $c$ (`Row.AtValue`). The parameter
vanishes exactly on the nilpotent cone on each side and admits
the smooth cutoffs in `NilParameter`.

`Data.MatchesNear` asks for the equality of the two stable orbital
integrals on every row with $c$ in a single neighborhood of zero.
`Data.germKernel` consists of classes in the second orbital quotient
whose evaluations vanish on all such rows in some neighborhood.
Its algebraic annihilator equals the subspace of the quotient dual
supported on the nilpotent cone.

Suppose also that every first test has a matching second test on
all rows, and that $e$ identifies the nilpotent duals on all such
pairs, as in VI.5.6 (4)–(5). Then $f,g$ match near zero exactly when
\[
 d([f])=(e d)([g])
 \qquad\text{for every nilpotently supported } d.
\]
Thus for any common parameters with the stated properties the
matching relation near zero is the same. This criterion concerns
germs of stable orbital integrals in the specified parameter. It
does not identify them with pointwise germs of test functions.
