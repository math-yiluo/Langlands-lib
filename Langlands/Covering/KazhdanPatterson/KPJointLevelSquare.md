# The positive square of the genuine level test

For a compact continuous test $g$ on a locally compact second countable group with left Haar measure $\mu$, `kpTraceRightSquare` places the adjoint test on the right in the convolution. Its value is

$$
(g*g^*)(x)=\int g(y)\overline{g(x^{-1}y)}\,d\mu(y).
$$

The left translation $y\mapsto j(a)y$ in this integral shows that the anti-genuine law for $g$ passes to the square. For an isometric action with continuous orbits and inversion-invariant measure, the integrated convolution identity and the inner product formula for the adjoint test give $T(g*g^*)=T(g)T(g)^*$. The order is chosen for the positive diagonal argument in `ContinuousLineData.discrete_square`.

On the split quotient of the rank-two cover, a projection measure is also right invariant, so Haar regularity gives the required inversion invariance. For a fixed exhaustion and a test $g$, `CoverPeriodModel.HasSquareBound` asks for continuous line data for the square and an eventual upper bound on the real part of the covering period minus the linear term of those data. Given the projection measure, a measurable compact exhaustion with vanishing exterior volume, and an anti-genuine $g$, `HasSquareBound.discrete` applies `discrete_square` to obtain the Hilbert–Schmidt property on genuine discrete inputs.

For `jointLevelGenuine`, the transformation law holds by coefficient averaging. The identity `jointLevelGenuine_discrete` then gives `HasSquareBound.levelAverage` for the finite level average of the original archimedean kernel. The spectral data and the upper bound remain hypotheses.
