# A positive ratio after isolating the target fibre

For a finite set of places and a family of irreducible admissible local models,
consider the indices whose types agree with the target at every place except
possibly $b$. This set counts copies, including any copies matching at $b$ too.
`HasKPPositiveFibre` adds to `HasKPTypeComparison` the condition that the sum of
their traces at the specified test at $b$ is a strictly positive real multiple
of the target trace. The test detects the target by the type comparison.

`HasKPTypeComparison.positiveFibre` derives this property under a comparison
with positive common factor, positive trace ratios at the two auxiliary tests,
and `HasKPPositiveTraceRealization` at every free place. The first test must
detect the target and select only its type. These comparison data may differ
from the ones supplying the initial type comparison.

First, `finite_of_selecting` transports the finite test list bound to the new
first test. The original bound and `HasKPFiniteTestLists.extract` give a copy
of the target type at $a$ with nonzero trace on the original first test. Every
copy detected by the new first test has this same type, so also has nonzero
trace on the original one.

Now use `HasKPTraceRealization.levelSelector` with the identity realization on
the covering groups. `HasKPFiniteTestLists.isolate` chooses a tuple of tests
with all target traces nonzero. The joint support selects only copies matching
off $b$. Transfer these tests to the comparison, keeping every indexed trace
unchanged and preserving the positive ray of each target trace. Write $d$ for
the product of target traces off $b$. Equivalence of the models there shows
that the product for each index equals $d$ times its trace at $b$ on the
specified fibre and vanishes elsewhere. The sum identity and multiplication of
positive ratios therefore give the desired comparison after cancelling the
common nonzero complex factor $d$. No positivity of the individual traces of
competitors is assumed.
