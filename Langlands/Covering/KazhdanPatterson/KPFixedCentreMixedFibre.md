# Cancellation on a union of fibres

`kpMixedTrace` multiplies the local traces at $b,w$ of each member of a
family. The term is set to zero unless the member matches the specified
targets away from $b,w$ and fails to match at $w$. There is no matching
requirement at $b$.

`HasKPTypeComparison.mixed` assumes irreducible models and targets, three
distinct places $a,b,w$ and a comparison at $a,b$ for the test $y$ at $b$.
For each arbitrary test $t$ at $w$ this function of the members has finite
support and sum zero. Repeated copies enter the sum individually. This
extends the argument of `HasKPFiniteTestLists.zeroFibre` from one fixed
family of types away from $b$ to all such families meeting the indicated
conditions.

First extract a contributing member at $a$, where the comparison test
forces the target type. Hence that test sees every member matching at
$a$. At each remaining place outside $a,b,w$ choose one test detecting
the target. Using these and $t$ at $w$ gives the required support bound
by the finite list condition of the comparison.

Partition by equivalence of all components off $b$, labelling a member
by its entire equivalence class. For each class meeting the support, take
a representative with nonzero term. Its mismatch at $w$ allows the
application of `HasKPFiniteTestLists.zeroFibre` to the trace at $b$.
The other factor at $w$ is constant on this class. Multiplying by that
factor gives sum zero on the class. Now sum over classes, using finiteness
of the support to justify regrouping. The bound can depend on both tests.
