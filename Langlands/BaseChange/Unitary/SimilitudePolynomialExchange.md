# Polynomial exchange in a similitude centralizer

`SimilitudeExchange.swap` replaces the exchanged idempotent $e$ by $1-e$.
`eq_one_of_corrections` recovers the identity after applying a ring map to
a unit if both corrections give the identity there. Indeed, multiplying
by the image of $e$ recovers the first summand of the original unit, and
multiplying the other correction by the image of $1-e$ recovers the rest.

`similitude_no_square_zero_of_exchange` proves that polynomial rigidity of
a similitude point excludes nonzero commuting square-zero elements in the
full algebra over $K$, provided an exchange exists over $K[t]$. Given
such an element $n$, form the unit $u=1+tn$ with inverse $1-tn$.
`SimilitudeExchange.correction_intertwines` makes its corrections into
commuting similitudes. Naturality of `affinePointsEquiv` identifies their
specializations with coefficient change. At zero each correction is the
identity, so polynomial rigidity gives the identity at one as well. The
two summands then give $1+n=1$. The argument uses the idempotent
construction from `SimilitudeSplitIntertwiner` and the polynomial test
from `SimilitudePolynomialPoint`.
