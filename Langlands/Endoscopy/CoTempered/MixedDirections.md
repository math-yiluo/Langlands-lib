# Two directions for the six standard intertwining families

For the mixed family in AGIKMS, Theorem 6.5.1, Steps 1 and 2,
`Mixed.DiagramStep` ranges over the five orders of `RegularStep`
and the bottom reflection. All orders and signed weights refer to
the source matrix coordinates. `DiagramStep.gap` gives a direction
with strictly decreasing real weights on the crossing pairs.

| Change of order | Direction | Reason |
| --- | --- | --- |
| Sorted to middle, on either side | Marked exponents | A crossing reverses a strict weight inequality. |
| Middle to bottom, on either side | Marked exponents | The order within a wing reverses for distinct weights. |
| Sorted reflection | One on moving copies and zero on residual blocks | A crossing reverses wing order at a tie. |
| Bottom reflection | One on moving copies and zero on residual blocks | A crossing reverses wing order. |

The last two rows use `Coordinate.horizontal_weight`. The real weight
of this direction is minus the wing label. Thus ties of the marked
exponents do not require a limiting argument for the initial domain.

`DiagonalBlocks` records the matrix representation on the split
component, the two cocharacter orders, the integral restriction
pairings of the chosen rational characters, and a duality identity
for the Weyl form. The last identity is available from `BlockBasis.dual`
when the corresponding basis data are supplied. `DiagonalBlocks.strict`
combines `Valuations.block_norm` and `coordinate_realPart`. The value
of the form against each matrix weight is a common positive multiple
of the corresponding real exponent. By faithfulness every relative
root in the cone test is a difference of two matrix weights. The two
sign conditions make their indices a crossing pair, so the root test
holds strictly. `DiagonalBlocks.direction` applies the table.

`DiagonalBlocks.region` applies `BlockOrders.rationalRegion` with the
specified admissible finite-length inducing representation and actual
quotient measure. Pulling its open cone back to the finite list of
rational norms gives a region of full convergence and compact
rationality. For any fixed shift, the ray with the direction above
eventually belongs to this same region by `Valuations.onLevi_ray`
and `TemperedIntegral.eventually_region`. The entry time can depend
on the shift. The result assumes the parabolic and block data and
does not assert that the marked parameter belongs to the region.
