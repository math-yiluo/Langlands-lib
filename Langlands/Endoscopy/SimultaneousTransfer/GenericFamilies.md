# Recognizing compatibility from the proper rows

Fix a local family with row laws and compatible descent data. Suppose a
source test and a tuple of auxiliary functions satisfy all the elliptic
matching equations. Then `compatible_iff_genericProper` says that the tuple
passes the automorphism, relevant restriction and irrelevant vanishing
tests exactly when it satisfies `genericProper`. This condition uses the
same source constant term for all occurrences over a given Levi. For each
proper coordinate, matching is required on some dense open subset of the
regular auxiliary space contained in the row set.

Elliptic matching puts the source class in the transfer domain. Its
canonical simultaneous tuple is determined there. On top coordinates,
row determination identifies each proposed class with this canonical
class. On a proper coordinate the two generic solutions agree by stable
local constancy on the intersection of their dense open sets. This
identifies the entire tuple and proves compatibility. In the other
direction, relevant descent on a compatible tuple gives generic solutions.
Full matching with the displayed parabolic integrals implies compatibility
without any slice variation assumption.

Assume now slice variation on every proper pair. Then
`mem_range_iff_matches` identifies the preimage in auxiliary tests of the
range of `domainTransfer` with those tuples admitting a single source test
satisfying both the elliptic equations and all proper equations. In the
forward direction choose a representative of a preimage orbital class and
extend the proper equations by variation. In reverse, the preceding tuple
identification applies. Taking representatives of simultaneous classes
gives `surjective_iff_test_range`, the equivalence of surjectivity on the
domain with this test characterization of all compatible tuples.
Neither the domain being the entire source nor transfer of arbitrary
proper Levi functions is required.

This is a consequence of the simultaneous matching and restriction
framework in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.1, pp. 56–57 and I.4.11(i)–I.4.12, pp. 95–97.
The parabolic formula here uses the normalization of `ParabolicIntegral`.
