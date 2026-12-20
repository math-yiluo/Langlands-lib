# Components of torsors for the group of units of a cover

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.4.1–4.4.3
(pp. 59–60), describes the Picard symmetry of a linear spectral curve in
terms of line bundles and studies its components. This module transfers
the connected family relation through the comparison of torsors with line
bundles. It works over a field $k$ and allows any morphism $p:Z\to Y$ over
$k$ with the indicated comparison data.

Suppose $J$ represents the units of the cover, with representing map $E$.
For a cartesian base change and a cartesian section of it,
`UnitRestriction.points_section` proves compatibility of the two changes
of group with $E$. On a test scheme, the two comparison isomorphisms of
fibre products compose to the map induced by the identity on the test.
The two projections verify that equality, and naturality of $E$ gives
the result on units.

Take the product of the cover with a parameter scheme $S$ and restrict
back along a $k$-point of $S$. Both squares are cartesian. Given the
torsor comparisons on the cover and its product, and an equivalence by
frames, `UnitTorsorEquivalence.toClass_fiber` identifies the resulting
line class with restriction of the family class. This applies
`toClass_pull` after composing the changes of acting group.

For affine $J$ over $Y$, `UnitTorsorEquivalence.componentsEquiv` gives
an additive equivalence

$$\operatorname{picardComponents}(Y,J)\simeq\operatorname{lineComponents}(Z).$$

The fibre calculation respects the generating relations in both directions.
For the inverse, lift the class of a line bundle family to a torsor on the
product by surjectivity of the class map. Isomorphism invariance gives the
inverse laws and the contracted product formula gives additivity. Evaluating
on representatives proves independence of the torsor comparisons chosen
on products, for fixed comparison on $p$ and fixed frame equivalence.

For finite flat $p$ locally of finite presentation and smooth affine $J$,
`UnitRestriction.components` obtains all the torsor comparisons from
`UnitTorsorStatement`, using stability under base change. The frame
equivalence is still an input. `components_lines` computes the result on
restricted frames. The identification of a particular matrix centralizer
with $J$ and the degree calculation on a smooth curve are separate questions.
