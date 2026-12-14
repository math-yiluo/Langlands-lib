# Transport of local centralizer models

`conjugateChartModel` transports a `CentralizerModelOn` when conjugation by
a fixed local unit identifies two subgroup families on every affine test.
The group scheme, affineness and reductivity are unchanged. Compose each
point equivalence with the restriction of the conjugation automorphism to
the test subgroups. The conjugating element on the test is `testUnit` of
the local unit. The coefficient maps carry it to the corresponding unit on
the next test, giving naturality.

`HasCommutativeTestCentralizers` requires commutativity of the algebra
commutant of the reference unit on each test. Under this hypothesis the
module proves two subgroup comparisons using `unitConjugation_unitary_iff`
from `UnitaryChartCentralizerConj`.

* `chartConjugation_ordinaryTest` starts with chart conjugation from the
  reference point to another unitary point. Both units satisfy the unitary
  equation on every test, so the comparison uses the trivial twist.
* `chartConjugation_twistedTest` starts with chart conjugation to a twisted
  norm. Scalar extension preserves the involution and the twisted norm.
  The twisted centralizer consists of units commuting with the norm and
  satisfying the unitary equation for the twisted involution on that
  commutant. The comparison applies because the twisted involution takes
  the norm to its inverse.
