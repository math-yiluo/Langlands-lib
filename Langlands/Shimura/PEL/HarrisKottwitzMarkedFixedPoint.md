# Markings before restriction to a regular fibre

`MarkedFixedPoint` records the equations of `MarkedFrame` on a raw correspondence fixed point. This separates the construction of the marking from identification of the regular index. The rational isomorphism to the reference object intertwines the algebra and Frobenius actions and pulls the reference polarization back to a rational unit multiple of the given one. It sends the source level orbit to the one prescribed by the inverse away coordinate. The lattice condition uses the inverse rational isomorphism and the shifted crystalline coordinate, as in `HarrisKottwitzIntegralFrameRealization`.

## Two components of the index comparison

`MarkedFixedPoint.away_conj` compares the away parts of the reference triple and `fixedPointCMData`. Choose the frame used by the latter. The level orbit equality gives a change of frame by right multiplication by $u=k x_1^{-1}$, where $k$ comes from the source level. Evaluating Frobenius equivariance on $1$ gives $\gamma u=u\gamma_0$ on the underlying algebra, with $\gamma$ the fixed point entry. The multiplier is determined by the underlying unit since the scalar inclusion is injective. Thus the same equation holds in the similitude group.

`MarkedFixedPoint.rational_conj` uses matching for both triples at a single finite place away from $p$, supplied by smallness of the level. Conjugacy of the away entries implies conjugacy of the rational entries over the algebraic closure of that completion. The transporter lemma from `HarrisKottwitzRegularAdelicLift` then gives conjugacy over $\overline{\mathbf Q}$.
