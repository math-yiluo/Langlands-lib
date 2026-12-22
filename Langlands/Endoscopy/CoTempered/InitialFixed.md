# The discrete end of the initial reduction

`InitialFixedStatement` isolates the fixed-label part of `InitialDualModels`
for AGIKMS, Lemma 7.2.2(2), p. 123. This is a derived implication. It concerns
the permutation $U^{-1}$ from tempered to dual labels, with its action given
by the same `PacketTable.Operators` as in the packet assignment.

Suppose `InitialDiscrete` holds at a tempered occurrence $σ$. In particular,
each present block of length at least two has multiplicity one and vanishing
top derivative. Assume `InitialFixed.Inputs` for every such occurrence.
These inputs include `JacquetSpectrum.Tests` on its actual representative.
They relate the first derivatives to maximal parabolic occurrences of twists
of unitary supercuspidals, give strict positivity and half-integrality of the
exponents, and put the corresponding blocks in the parameter.

* For a group other than full even orthogonal, `First` asks that any nonzero
  proper standard Jacquet module of the rational pullback yield such a
  maximal occurrence on the original group.
* For full even orthogonal groups, `Full` is required in the absence of all
  these maximal occurrences. Either the admissible irreducible label type
  is a subsingleton, or there is index-two data for the identity component,
  the model satisfies its signed trace computations, and the model and the
  original representative admit a nonzero intertwiner on that component.
  On outer tests the raw trace must be the original character. Finally, the
  assigned rank must be even or the original restriction must be reducible.
  The second alternative allows an odd rank when the outer character vanishes,
  as for the reducible restriction in AGIKMS, Example 4.4.1, pp. 88–89.

Under these hypotheses $U^{-1}$ fixes the code of every such $σ$. This
comparison does not assert the hypotheses for an arbitrary packet table.
