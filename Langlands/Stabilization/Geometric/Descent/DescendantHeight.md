# Heights and central embeddings under localization of a descendant

The Jordan decomposition in Arthur, *A stable trace formula II. Global
descent formulas*, §1, uses the descendant with the induced central data.
This module derives two compatibility properties needed for `JordanSlice`
from a global equality of central embeddings.

`GlobalDescendant.IsLocalization` requires that, in the chosen local
component coordinates, each local inclusion is the base change of the
global one. For a map satisfying this equation,
`ComponentLocalization.toPlacePoints_map` compares the action on local
points and on points over the completion. The proof passes through the
coefficient comparison for base change, then uses naturality under the
isomorphism of the two presentations of the completion.

As in the central embedding calculation in `CentralHeightProof`, insert a
point at one place and the identity everywhere else. Equality of these
adelic points after applying the inclusion gives the local height formula
by functoriality of the character logarithm. Summing the local formulas
gives `IsLocalization.height` on the finite product.

Suppose the embedding of the descendant torus followed by the inclusion
equals the ambient torus embedding after a specified isomorphism of tori.
For $S$ containing every infinite place, `domain_indices` identifies
the domains with those on the corresponding global components by
uniqueness of their indices. The height of a point of the descendant
domain comes from the real character dual of its torus. Transport that
preimage by the torus isomorphism and use composition of the dual maps to
prove `IsLocalization.mem_domain`. Base change of the same equality of
central embeddings yields the local identities in `IsLocalization.respects`.
