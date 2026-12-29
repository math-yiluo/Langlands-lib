# Identifying the normalized rows

`kernelRows` proves `KernelRowsStatement`. The argument uses the
normalization of `LieKernel.Kernel.J` on regular points and uniqueness
for compatible quotient measures.

First evaluate the finite sum of linear forms defining `OrbitRow.value`
on the test. For each index the given regularity proof selects the
regular branch of `Kernel.J`. The resulting integral uses the very same
quotient measure as `KernelRows.term`. Associativity of multiplication
identifies the coefficient times the normalized orbital integral with
the product of the two coefficients times the raw integral.

For the second assertion apply coherence with conjugating element
one. Equality of the stabilizers makes this a transporter, so the
centralizer Haar measures have the same image in the ambient group.
After identifying the subgroups, their closedness makes the inclusion
a measurable embedding. Its pushforward is injective. With the two
centralizer measures now identified, `QuotientIntegration.IsCompatible.unique`
gives equality of the measures on the common left quotient. The ambient
group is locally compact by the rational point topology theorem.

Finally apply the first assertion to the source and target families.
An `OrdinaryRow` packages \(y\), its membership in the row set and
the two rational transversals. In one direction extract existence
from `OrdinaryMatches` and apply the comparison to each such tuple.
In the converse direction supply existence and form the tuple for
every requested pair. In both directions the target weights simplify
by \(1z=z\).
