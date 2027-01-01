# Transport into the full family at the reference position

For a Weyl position, comparing a chosen transfer with another chosen
transfer would impose a compatibility condition on the choices of
matching functions. `ProductLevels.fullPairs` and `fullGenerators`
use `FullProductGenerators` to give the reference position access to
every pair in the span of locally matching insertions in the proper
case. At the other end one can still use `ProductLevels.generators`.
The families keep the same original presentations. Moving to the
original set of places preserves the uniform source (`full_source`),
target finiteness (`full_targets`) and the specified transfer identity
(`full_realizes`).

`Changes.FullTransport` asks for one map taking the chosen generators
to the full reference family. On the source the hypothesis is a
measure preserving change of variables on each centralizer quotient,
with equality of the scaled integrands almost everywhere for every
generator. The classes are related by the specified Weyl permutation.
For each visible index `Common.ConjugateTests` asks for projections
from a common group with torus reflection, measures there, and
pointwise equality after one conjugation per component. The same
conjugation works for every generator on that component.

`commonOrbitals_of_conjugate` applies right translation on the common
quotient via `targetTransport_of_conjugate`, using finiteness of the
target tests. In `full_productPairs` the source comparison gives equality
of ordinary orbital integrals by `Measures.orbital`. The common target
comparison then gives equality of stable evaluations through
`moves_of_orbitals`. The passage to the span uses `moves_of_generators`.

`Coordinate.fullReference` uses this result at every position with a
single reference row, the span of the transfer on the full family.
`references_of_full` assembles these references assuming the
representative weights, the arithmetic generators and their coordinates,
and `FullTransport` at every position. These hypotheses include the
arithmetic row and the flag comparisons. This construction is an
alternative to the use of `Reindex` in `WeylGeneratorRows`.
