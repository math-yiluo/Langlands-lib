# Hilbert and Fréchet representations

`IsJointlyContinuous π` expresses continuity of \((g,v)\mapsto \pi(g)v\),
the condition in Borel–Wallach, §0.2.1. The action is a monoid homomorphism
from the group into the continuous linear endomorphisms. Its value at \(g^{-1}\)
is the inverse of its value at \(g\). `IsTopologicallyIrreducibleLC π` requires
a nonzero carrier and says that the only closed invariant subspaces are zero
and the whole space.

`IsAdmissibleLC π K` uses the intertwiners in Borel–Wallach, §0.2.4. It tests
finite-dimensional continuous complex representations \(\tau\) of \(K\)
in matrix coordinates and asks that the subspace of linear maps \(T\) with
\(T(\tau(k)x)=\pi(k)T(x)\) be finite-dimensional. For the compact \(K\) of
Borel–Wallach, this is the finite-multiplicity formulation of the isotypic
space condition. The predicate is defined for any subgroup with its subspace
topology. All three predicates use only a topological complex module as
carrier. For a normed carrier their bodies reduce to those of
`Langlands.Archimedean.IsContinuousRepresentation`, `IsTopologicallyIrreducible`,
and `IsAdmissible` in
[`SmoothVectors`](../Archimedean/SmoothVectors.md).

`HilbertRepresentation G` bundles the Hilbert case of Borel–Wallach,
§§0.2.2–0.2.3. It supplies a complete complex inner product space with a
jointly continuous action using the Library's normed continuity predicate.
`HilbertRepresentation.IsEquivalent` asks for a continuous complex-linear
isomorphism intertwining the two actions, as in the equivariant maps of
§0.2.1. `HilbertRepresentation.IsIrreducible` uses the Library's topological
irreducibility predicate. `HilbertRepresentation.IsUnitary` requires
preservation of the given inner product by every group element.

`FrechetRepresentation G` bundles the Fréchet case of §0.2.3. Its compatible
additive uniformity defines completeness and induces the topology. The
carrier has continuous complex scalar multiplication and is locally convex
for the real action by restriction of scalars. First countability supplies
the countability condition for metrizability of the Hausdorff additive group.
Hausdorffness is explicit because local convexity alone permits the
indiscrete topology, even on a nonzero complex vector space.

## Source

A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed. (2000), §§0.2.1–0.2.4, printed
pp. 2–3 (PDF pp. 21–22), and the convention on Hausdorff spaces in §0.1.7.
Source ID `borel-wallach-2000-continuous-cohomology-2nd-ed` and retained PDF
SHA-256 `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
