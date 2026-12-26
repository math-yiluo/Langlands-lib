# Aubert action on discrete sources and isolated inductions

`InitialOperatorsStatement` combines [fixedness](InitialFixed.md) and
[movement](InitialMovement.md) for the isolated pair in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Lemma 7.2.2, printed pp. 122–124. This is a conditional reduction to
comparisons on representations.

Fix the Jacquet table, the local operators, a permutation realizing their
duality action and a system of induction operators with the
[degree cut](InitialCut.md). Assume the maximal Jacquet tests and model
comparisons `InitialFixed.Inputs` at every discrete source and separation
of packet labels in the family spectra. Then the inverse permutation
fixes the codes of all discrete sources.

Fix a line $b$ with `InitialCut.Line` and actual normalized induction
counts at segment length one. For discrete sources with no block on $b$,
assume `InitialColumn.Geometry` at the specified Levis whenever the
source is eligible and its degree plus twice the rank on $b$ is within
the cap. Then each nonzero retained column from such a source has a
constituent moved by the inverse permutation.

The geometric input requires admissibility of the induction. Given its
finite length, on a connected target one needs the maximal cuspidal
induction description of its class pulled back to the rational points.
On a full even orthogonal target one needs an index-two description and
a constituent of positive Jordan–Hölder multiplicity with the signed
complex calculation for that class or the plane calculation. These
comparisons concern the actual induced representation at the Levi.
