# Charts for the first and middle frame vectors

Fix an involutive algebra, a unit coefficient $a$, an axis $s$ with vector
$v_s$, an idempotent $e$ and a scalar $c$ with $c+c=1$. Write $W_a$ for
`FrameAxis.weight`, which left multiplies the first entry by $a$.
The raw coordinates of $v$ are $x=W_a(v-v_s)$, inverse to translating
the weighted displacement by $v_s$. The corrected coordinates are
$x+\operatorname{correction}_s(x)$ from `HermitianFrameAxis`.
`norm_corrected_raw` expresses the norm as the axis level plus the
deviation of these corrected coordinates for symmetric $a$. This
deviation is symmetric since the inverse coefficient is symmetric.

`FrameAxis.orbitTest` requires zero deviation and membership of the
complementary vector in the projected orbit. It is measurable under the
stated topological and continuity assumptions when the orbit is compact.
`IsFrameFiltrationAt.preimage_orbitTest` recovers the orbit by this test
on corrected coordinates and membership of the raw coordinates in the
lattice cube. This is `displaced_mem_orbit_iff` in the inverse coordinates.
`IsComplementFrameTwist.preimage_orbitTest` identifies the two tests by
`deviation_twistCube` and `mem_complement_iff`.

For a compact open lattice with `IsFrameFiltrationAt`, apply any additive
map $L$ to the norm. The level coordinate change subtracts $L$ of the
axis level. `IsFrameFiltrationAt.fiberChart` gives an `IsFiberChart` on
the raw preimage of the cube with common level map $L$ of the deviation.
If $(W_a)_*\mu=m\omega$ for source Haar measures and $\rho=n\kappa$
for the base measures with $\rho$ Haar, the chart uses exactly $m,n$,
assuming $m\ne 0$. Translations preserve Haar measure, and the correction
preserves the restriction of $\omega$ to the cube by `changeOfVariables`.
Thus both axes use the same factors.
