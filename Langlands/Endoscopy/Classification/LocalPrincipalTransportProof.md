# Summing the transported orbital values

`PacketTable.GLComparison.principalTransport` deduces `CosetDescent`
from `CosetTransport`. It retains the compact levels, the bound implicit
in eventuality, the row lists, the source index map and the transfer
factor relation of the hypothesis.

For a test whose nonzero set misses an orbit, the weighted integrand
vanishes pointwise. This follows on a representative of each quotient
class because the character is trivial. Hence the normalized orbital
value is zero. A finite sum with scalar coefficients can therefore be
restricted to the subtype of orbits meeting the nonzero set.

For `Descent.Pairs`, reindex these restricted sums by the given
equivalence. The relation between the paired indices ensures equality
of the coefficients, and `Descent.Transports.value_eq` from
`LocalPrincipalTransportValue` gives equality of the corresponding
normalized orbital values.

On the source side take the indicator of one ambient index, and on
the Levi side its pullback by the source index map. Expanding the
dependent sum gives precisely the sum over the fiber of that map,
including when it is empty. On the target side use constant coefficient
one for each fixed Weyl label and expand the dependent sum over the
Levi rows and their target indices.
