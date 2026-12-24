# An integral edge from split torus coordinates

This construction implements a geometric step in the two paths of AGIKMS, Theorem 6.5.1, Steps 1 and 2 (p. 115). It separates the position of two flags in the ambient group from the integral normalization on the edge between them.

`FlagTorus.node` takes the parabolic of an integral rank cocharacter and equips it with inducing characters and a smooth representation of the Levi on rational points. `onModel` transports the diagonalization along the equality between the composite Levi inclusion and the given embedding.

At a vertex, `FlagSeries.Coordinates` records the split torus and an order defining the parabolic, together with the powers of the inducing characters on each positive block axis and a basis for the real duality construction. The power on its own axis must be nonzero. `Coordinate.dilation_pair` computes the pairing for a signed matrix label by additivity. On the zero label the dilation vanishes and the auxiliary degree is one.

`Matches` compares the target subgroup with the parabolic of the transported cocharacter of the second order. `matches_of_direction` proves it from equality of cocharacters on the target split component and compatibility of the torus map with the Levi lift. Pulling back along inverse conjugation gives `pulled` by the common Levi identity. The displayed cocharacters have weights $-s_i$ and $-t_i$, respectively. For the cocharacters chosen by the root presentations, only the signs on relative roots are needed; see [the order comparison](FlagWeights.md).

`Coordinates.edge` forms the pulled back presentation, uses the basis to obtain duality and applies `OrderedDiagonalBlocks.ofOrders`. This gives a [`FlagSeries.OrderedEdge`](OrderedFlagPath.md) with the specified scale, the input to `OrderedEdge.integral`. The lift, equivalence of inducing representations, coordinate data, comparison of the target, compact orbit mass and regular ratio with denominator nonzero somewhere remain inputs. The construction does not identify any particular classical lift or compute its self-dual measure.
