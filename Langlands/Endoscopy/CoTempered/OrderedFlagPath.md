# The two paths of flag integrals from relative-root orders

`FlagSeries.OrderedPaths.diagram` constructs the six families of standard integrals
in AGIKMS, Theorem 6.5.1, from rational flags of a connected reductive group over a
nonarchimedean local field. The [vertices, moves and sorted reflection](FlagPath.md)
are those of `FlagSeries`. Here each edge uses [order comparisons on relative roots](OrderedDiagonalBlocks.md).
The ranks need not be the negatives of the weights of the cocharacters chosen by
the root presentations. The construction does not supply classical flag data or
assert equality of the two composites.

## Integrals in the two paths

Write $x$ for the exponents at the mark and $a$ for the wing labels in the common matrix indexing. Let $S(a),M(a),B(a)$ denote `BlockOrders.sorted`, `middle` and `bottom` at $x$. Each `OrderedEdge` includes the faithful matrix representation in the source coordinates, the root presentation after pulling back the target, the diagonal block data for its two orders, a positive compact orbit mass, and a ratio of regular functions whose denominator is nonzero somewhere on the slice. `Move.OrderedData.integral` applies [`FlagCompact.Ordered.fromMass`](OrderedFlagMass.md). In particular these inputs specify the normalization without supplying a continued operator or a region of convergence.

`OrderedEdge.chamber` carries the open convergence region of `fromMass_chamber` to the ordered edge. For any strict direction it includes the tail after each fixed shift. Membership in the integral domain requires in addition that the edge denominator be nonzero.

| Arrow | Orders of the source and pulled-back target | Direction test |
| --- | --- | --- |
| Reorder | $S(a)\to M(a)$ | `RegularStep.left` |
| Long | $M(a)\to B(a)$ | `RegularStep.long` |
| Bottom reflection | $B(a)\to B(-a)$ | Bottom case of `DiagramStep` |
| Sorted reflection | $S(a)\to S(-a)$ | `RegularStep.top` |
| Translated reorder | $S(-a)\to M(-a)$ | `RegularStep.right` |
| Translated long | $M(-a)\to B(-a)$ | `RegularStep.translated` |

`OrderedPaths.diagram` starts with admissibility and finite length only at the sorted source, transports both along the moves and uses the indicated tests to construct all six integrals. `IntegralDiagram.ofChart` joins the sorted reflection to the translated reordering. The top lift and identity on vectors are the ones required in `IntegralDiagram`. The representative lemmas record the two reflections and the translated reordering, and `bottom_scalar` records the orientation of the supplied regular ratio. Identifying the masses and ratios with self-dual and parameter normalizations, and controlling poles at the marked parameter, are separate steps.
