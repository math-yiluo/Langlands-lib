# Compactness of the height fibers of a standard integral

`intertwiningHeightFiber` proves `IntertwiningHeightFiberStatement` by
supplying `StandardChart.HasDecay` from `IntertwiningHeightBound`.

Choose a common split component and root presentations of the two
parabolics. Enlarge the common compact subgroup to a compact open
subgroup. Using the cocharacter presentations from `IntertwiningCoordinates`,
form the point decompositions used in `IntertwiningContinuation`.
The parabolic character decay theorem gives an estimate with exponent
one in a nonempty region of unramified characters.

Fix one such character \(\chi\). The open cell contraction identifies
each radical quotient class with a representative in the opposite
radical. For this representative \(y=i(m)uk\), the estimate bounds
\( |\delta^{1/2}(m)\chi(m)|\,\|y\|_\rho\) by a uniform constant.
The half modulus is trivial on the common rational norm kernel by
`rationalCommonNormKernel_le_ker_parabolicLeviHalfModulus`, so the
product is an unramified character on the original Levi points. The
closed matrix representation has compact norm sublevel sets. These
are exactly the inputs of `HasDecay.compact`, which handles the passage
from ordinary characters to fixed twisted height.
