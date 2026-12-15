# Supported pairs of double-coset tests

`orbitLevelTest` is the complex-valued function of the rational Hecke
algebra element attached to a single double coset. Its continuity follows
from discreteness of the level quotient, its two invariances from the Hecke
algebra action, and its values on the support from `heckeElement_apply`.

`card_finiteOrbitDiagonal` specializes `card_ordinaryTwistedTest` to these
tests with the normalizations of `FiniteCentralizerHaar` and
`FiniteCentralizerQuotient`. It assumes volume one at both levels, stability
of the second level under the twist, freeness on the supported pairs, and
a finite parametrization of their double quotient by the rational diagonal
and product level. It computes the cardinality as the prescribed covolume
times the ordinary and twisted orbital integrals.

The local regular orbital measure data give right invariance of the ambient
Haar measures by `IsCompatible.isMulRightInvariant`. Regularity on the
second-countable locally compact quotients and the Haar property on the
closed centralizers give sigma finiteness. Discreteness of the diagonal
then supplies a compatible counting quotient of the ambient product by
`compatibleMeasureExists_counting`. For its quotient inside the product
centralizer, `finiteOrbitDiagonal_quotient` supplies the required total
mass. The two quotients enter the count in stages.
