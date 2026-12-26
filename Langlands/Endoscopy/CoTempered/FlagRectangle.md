# Six standard integrals on the flag models

This is a construction of the two paths in AGIKMS, Theorem 6.5.1, Steps 1 and 2 (p. 115), for a connected reductive group with diagonal block data and a common rational Levi. It gives an `IntegralDiagram` of standard intertwining families on the literal point parabolics. The six normalizing ratios and compact orbit masses are parameters of the construction.

## Flags and representations

`FlagTorus.Frame` specifies characters of a single Levi, their powers on the split axes, and an element normalizing the Levi embedding. Its induced map on the split component reverses and negates the moving axes while fixing the residual ones. The moving degrees are invariant under reversal. The residual exponents are positive and distinct after grouping.

The signed ranks determine the sorted, middle and bottom parabolics. The left column uses the same smooth admissible representation of finite length of the rational Levi at all three flags. The right column uses its translate by the given representative at each flag. The vertical arrows carry the sorted representation to the middle and the middle to the bottom, in each column. The horizontal arrows go from the left to the right at the sorted and bottom flags. The four vertical representatives are the identity. Both horizontal representatives are the given normalizer.

## Construction and comparison

`BasisAt` supplies the maximal split basis for each of the three unreflected presentations. `coordinates` recovers the displayed torus realizations and `reverses` supplies the translated ones. `left`, `right` and `across` use the comparison of defining cocharacters to construct the six `OrderedEdge` inputs. On the right the matrix labels are reversed, so their exponents at zero stay the same and their wings change sign. These facts verify the two translated convergence tests. Each edge gives a continued integral with its own initial region.

`Rectangle.diagram` uses `IntegralDiagram.ofChart` at the sorted translate. `product` compares products as actual elements of the group, and `coefficients` compares the two composites of maps between inducing spaces at every twist. The four scalar formulas away from the change of chart follow by definition. For the top and upper right arrows, transport the initial region and scalar along equality of the charts and evaluate at the twist.

These results do not identify a particular packet representation or establish the self-dual masses, the normalization ratios, holomorphy at the marked parameter or commutativity of the two composites of induced intertwining operators.
