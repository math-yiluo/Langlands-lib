# Support size detected by rational homology

`RationalHomologyConcentratedAt` requires every cycle outside a specified
degree of the rational standard complex to be a boundary. Degrees count
removed simple roots. Assuming `RationalAubertExactStatement`, a finite
length representation with this property at `m` belongs to the rational
rank category of rank `r - m`, where `r` is the number of simple roots.
The subtraction takes place in the natural numbers.

The argument uses the support decomposition and the terminal comparison
in `RationalAubertSupportIso`. Suppose a summand lies on a support indexed
by `I`. The support Jacquet vanishing theorem kills the Jacquet modules at
indices of size smaller than `I.card`, since associated indices have equal
size. Thus the degree after `r - I.card` vanishes. If `r - I.card` differs
from `m`, the retract argument in `TerminalRetract` forces the terminal
quotient of that summand to vanish. It is isomorphic to the Aubert image of
the summand. The assumed exactness statement gives preservation of length
by `rationalAubertFunctor_length`, so the summand is zero.

For each irreducible subquotient, choose a cuspidal series and take the
component of the original representation at its association class. The
central projector acts as the identity on the subquotient. A zero component
would force that subquotient to vanish, contradicting its length one.
Consequently `r - I.card = m` for the chosen support. Since `I.card ≤ r`,
this gives the required rank.
