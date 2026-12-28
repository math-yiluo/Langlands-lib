# Comparing Chevalley realizations over isomorphic fields

`LeviCoordinates.ChevalleyFieldComparisonStatement` uses a pair of Levi
coordinate systems with `CommonChevalley` data. The two sets of integral
Chevalley matrices come from a single choice on a lifted root datum. In
particular their matrix sizes agree.

Let $e:E\simeq E'$ be an isomorphism of algebraically closed fields in the
respective universes of the coordinate systems. Choose a Chevalley group
scheme for each realization over the corresponding field. The statement
asserts the existence of two equivalences.

* A group equivalence on field points carries the matrix of each point to
  its entrywise image under $e$.
* An additive equivalence on the Lie kernels carries the Lie matrix of
  each tangent vector to its entrywise image under $e$.

The group matrices use the given embeddings in the general linear groups.
The Lie matrices use the differentials of those embeddings. This internal
comparison is intended to identify the residue realization of an integral
model with a realization over the residue field chosen for a split chart,
including when the fields belong to different universes.
