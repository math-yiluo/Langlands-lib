# Weil determinants of individual blocks and direct sums

The block decomposition of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.5 leads to two tests for the coordinates used in [tensor range](TensorRange.md) and [character twists](ProperUnitCharacters.md). Both tests are derived here.

For representatives $\rho_b$ of the blocks and a map $q$ from their common Weil group to the catalogue units, `WeilDeterminants` requires
$$
  \det_{\{b\}}(q(z)) = \det(\rho_b((z,1),1)).
$$
`LineTests` requires the degree-one catalogue determinants to detect the identity in the unit group and every finite-image continuous Weil character to occur as a degree-one Weil determinant. Given the comparison above, `LineTests.characters` gives the two character tests for $q$. Indeed each catalogue determinant pulls back to a continuous character by continuity of the Weil representation and the determinant. Coverage then gives descent through $q$. Also `LineTests.unique` gives uniqueness of $q$ by applying detection to the quotient of two proposed values. These arguments do not prove surjectivity.

For an ordinary catalogue, `OrdinaryCatalog.ordinary_iff` characterizes `OrdinaryDeterminants` by multiplicativity of the catalogue determinant on multiset sums and existence of a surjective $q$ satisfying `WeilDeterminants` for the catalogue representatives. To pass from singletons to arbitrary multisets, first take determinants in the intertwining identity relating the table and catalogue representatives. Both complex $\mathrm{SL}_2$ factors are perfect, so their images under the determinant character are trivial. Multiplicativity gives the empty determinant by cancellation and the product formula by multiset induction. Conversely evaluate the full comparison at the odd special orthogonal index of rank zero with both $\mathrm{SL}_2$ entries trivial. Surjectivity and the product formula give multiplicativity, and the same comparison on singletons gives the desired Weil determinants.
