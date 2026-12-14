# Local Hecke scalars on irreducible adelic summands

Let $P$ be an irreducible invariant summand with `SummandFactorization` data
and let $K$ be its chosen level at $p$. When the local component has a line
of $K$-fixed vectors, `summandCharacter` is the multiplicative character of
the Hecke corner on that line. In other dimensions the definition assigns the
constant one monoid homomorphism. The character respects the involution and
is bounded at each test by the maximum of one and the test's $L^1$ norm.

If the fixed space has dimension at most one, `placeHeckeOperator_corner`
identifies the operator on $P$ of a corner test with the character value times
level averaging. In dimension zero `placeHeckeOperator_indicator_zero` shows
that level averaging itself vanishes on $P$.

## Origin and proof

The argument uses the embedding from `SummandFactorization` and the splitting
`IsotypicTrace.exists_split`. Given a local operator identity, take the closed
subspace of $P$ on which the corresponding difference vanishes after every
adelic translation. Translating the embedding away from $p$ gives another
local intertwiner, so `RestrictedTensor.heckeOperator_occurrence` shows that
this subspace contains the original embedding's range. Invariance and
irreducibility give the identity throughout $P$.

Locally, first project to the fixed space using the normalized indicator.
Right invariance makes this projection redundant before a corner operator.
On the fixed space the scalar identity follows from the fixed line character
or the uniqueness of vectors in a zero space. The involution and bound follow
from the corresponding properties in `SummandFactorization` and the explicit
constant value in the other case.
