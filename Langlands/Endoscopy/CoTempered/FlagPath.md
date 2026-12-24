# The two paths of flag integrals

`FlagSeries.Paths.diagram` constructs the six families of standard integrals for the diagram in the proof of AGIKMS, Theorem 6.5.1, from rational flag data. This is a construction for a connected reductive group over a nonarchimedean local field. It does not establish the existence of the data for any particular classical parameter or the equality of the composites.

## Point series and lifts

A `FlagSeries` specifies the Levi and parabolic embeddings, a compatible root presentation, indexed rational characters and a smooth representation of the Levi point subgroup. `series` uses a common `FlagCompact` for the compact model. Affineness and local finite type of the Levi follow from reductivity. The factor of the split component through the maximal split torus is monic since its composite with the torus inclusion is monic. The relative Weyl group is finite by the maximal split torus theorem.

A `Move` specifies the representative, the isomorphism between Levi schemes realizing conjugation, pullback of the characters and the coefficient equivalence. The last item identifies the target representation with the source pulled back along the inverse Levi equivalence. Finite length passes through that pullback and the resulting smooth isomorphism. The Weyl change transports admissibility.

On the sorted flag a `Reflection` needs only a representative and its Levi automorphism. Pullback by the inverse automorphism gives the target rational characters. Pulling them back once more by the automorphism gives the original list. The representation is that of the literal translated series and the coefficient identification is the identity. `Reflection.chart_eq` identifies the two presentations of the twists.

## Integrals in the two paths

Write $x$ for the exponents at the mark and $a$ for the wing labels in the common matrix indexing. Let $S(a),M(a),B(a)$ denote `BlockOrders.sorted`, `middle` and `bottom` at $x$. Each `Edge` includes the faithful matrix representation in the source coordinates, the root presentation after pulling back the target, the diagonal block data for its two orders, a positive compact orbit mass, and a ratio of regular functions whose denominator is nonzero somewhere on the slice. `Move.Data.integral` applies `FlagCompact.fromMass`. In particular these inputs specify the normalization without supplying a continued operator or a region of convergence.

| Arrow | Orders of the source and pulled-back target | Direction test |
| --- | --- | --- |
| Reorder | $S(a)\to M(a)$ | `RegularStep.left` |
| Long | $M(a)\to B(a)$ | `RegularStep.long` |
| Bottom reflection | $B(a)\to B(-a)$ | Bottom case of `DiagramStep` |
| Sorted reflection | $S(a)\to S(-a)$ | `RegularStep.top` |
| Translated reorder | $S(-a)\to M(-a)$ | `RegularStep.right` |
| Translated long | $M(-a)\to B(-a)$ | `RegularStep.translated` |

`Paths.diagram` starts with admissibility and finite length only at the sorted source, transports both along the moves and uses the indicated tests to construct all six integrals. `IntegralDiagram.ofChart` joins the sorted reflection to the translated reordering. The top lift and identity on vectors are the ones required in `IntegralDiagram`. The representative lemmas record the two reflections and the translated reordering, and `bottom_scalar` records the orientation of the supplied regular ratio. Identifying the masses and ratios with self-dual and parameter normalizations, and controlling poles at the marked parameter, are separate steps.
