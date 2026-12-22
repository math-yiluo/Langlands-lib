# Distribution labels on a fixed semisimple slice

For the Jordan coordinates of Arthur, *A stable trace formula II. Global
descent formulas*, §1, pp. 11–14, fix a semisimple slice $J$ with lift
$s$ of $x$, ambient distribution basis $A$ and block $p$. The
unipotent coordinates include nonorbital distributions as on pp. 16–17.

`OrdinaryLabels` selects the indices $i$ of the invariant basis in $p$
whose semisimple class is the orbit of $s$ modulo the central torus.
The lift itself belongs to that orbit. Projecting it shows that
`quotientClass` is exactly the conjugacy class of $x$ in the specified
component of the quotient.

`StableLabels` selects stable indices of the extended basis in $p$.
The connected descendant must be quasi-split at the given places, and
$p$ must contain the orbit of the chosen lift. The distribution must
depend only on the ambient stable germ along this slice. This last
condition localizes the family within a block defined using geometric
conjugacy. The construction does not identify geometric conjugacy
with stable conjugacy for disconnected centralizers.

The two families of linear forms are independent by restriction of the
bases of `A.U p` followed by its injective inclusion in the test dual.
Given `GermTransport`, compatible component actions and `BasisOn` for
the appropriate family, `ordinaryLabelsEquiv` and `stableLabelsEquiv`
identify the distinct local orbits with the labels on this slice.
In the stable case surjectivity of the projection from realizing pairs
is also required. The proof uses the range identity of `BasisOn` and
the equality criteria for the transported forms. In either case the
image label is characterized by agreement with the unipotent orbit
average on all matched test pairs. For the converse, each ambient
test has a match and the family is injective.

These are correspondences on a specified slice under explicit
normalization and local descent hypotheses. No assertion of the
existence of global lifts is needed.
