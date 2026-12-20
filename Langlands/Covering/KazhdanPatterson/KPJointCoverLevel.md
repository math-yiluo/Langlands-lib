# A compact open subgroup fixing the joint level

For proper product coordinates \(q:U\times G\to Y\) with open image and an
open subgroup \(L\) of \(G\), `kpJointOpenProduct.levelSubgroup` is
\(q(U\times L)\). To see that it is open, factor the map through its range.
The resulting surjection is proper and hence a quotient map. The preimage
of the proposed subgroup is open because it contains the open subgroup
\(U\times L\). The range itself is open in \(Y\). If \(U\) and \(L\) are
compact, the image is compact by continuity.

`KPTraceCoverData.exists_jointCoverLevel` applies this construction to
the finite adelic cover in rank two. Take a nonempty finite set of places
with tame complement, local splitting data on it, and arbitrary open
subgroups at those places. There is a compact open subgroup in the finite
adelic cover that fixes every vector in the joint fixed space inside the
genuine discrete outside level.

Indeed, van Dantzig's theorem provides smaller compact open subgroups at
the selected places. Take their product as \(L\) and the entire compact
product of lifted levels outside the set as \(U\). Invariance under \(U\)
follows from `outsideSpace_eq_jointCoverTail`. On the selected places,
`jointCoverMap_single` identifies each single-coordinate action with the
prescribed adelic embedding. Finite induction then gives invariance under
all of \(L\). Multiplication gives the assertion for the image subgroup.
