# Compact lifts of twisted conjugators

`Langlands.BaseChange.Unitary.similitudeLevelCosets` proves `SimilitudeLevelCosets`.

Cover a compact adelic set by finitely many translates of the inverse image of the open product level. The translating points lie in the local levels almost everywhere by the first assertion of `similitudeUnitStableSum`. This proves uniform membership for the compact set.

For the second assertion, write $J$ for the compact product level in the finite adelic group. Consider the compact set of products $(1,z)y$ with $z\in J$. The orbit map from the left quotient by the twisted centralizer is a closed embedding by `isClosedEmbedding_twistedOrbitFunction_id`. The preimage of this compact set is therefore compact. The open quotient map allows the choice of a compact set of conjugators whose classes cover that preimage.

Omit the finitely many places where $y$ or a member of this compact set of conjugators can project outside the level. If a local conjugator $x$ carries the component of $y$ into the level by twisted conjugation, insert $x$ adelically at that place. Its twisted conjugate of $y$ differs from $y$ only there, so it lies in the compact set $(1,J)y$. Its quotient class has a representative in the chosen compact set of conjugators. Projecting the equality of cosets expresses $x$ as a twisted centralizer element times a level element.
