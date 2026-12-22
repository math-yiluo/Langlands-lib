# Reordering in the inducing spaces

`MatchedReorder.Tests` describes the change of flag on the two sides of
the diagram of AGIKMS, §6.4 and Theorem 6.5.1, Step 1 (pp. 111–115).
Fix the matched pair of standard integrals and the identification of
the initial sorted source. Give coordinates for the other three spaces.
The same-Levi operators are multiples of the respective integrals, and
the products of these multiples with the translation factors must both
equal the specified scalar. The two occurrences of the inducing extension
and the two normalized operators are tested only at the identity.

`Tests.models` uses equivariance to extend each test to all group
elements. Indeed an equality of evaluations at the identity applied to
the right translate of an arbitrary section gives the equality at the
translating element. For the two extension tests the second map is the
pointwise induced change of values. The resulting four equalities allow
`MatchedReorder.models` to identify the two normalized operators with
the matched family. `Tests.source` records that the original sorted
source coordinates are retained. The equality between the two paths
through the change of flag is not among the four tests.
