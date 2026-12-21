# Adjacent height ratios for a unipotent chart

`DensityGalleryStatement` is a conditional reduction of the moving
orbit calculation for Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–195. It uses the unipotent
measure and the adjacent parabolic argument of Arthur, *The local
behaviour of weighted orbital integrals*, §§5–6, pp. 245–253. The
statement keeps the marginal in the reference parabolic separate from
the additive Haar measure on which polynomial estimates are applied.
It does not prove the reduction or construct the geometric inputs.

## Hypotheses

Use a local field of characteristic zero with dense general positions,
a radical orbit, `DensityData` with joint coordinates, a degree bound,
a root set with a Levi space and the corresponding Levi and extremal
data. Each raw vector $p_\omega$ has `TriangularOutput` in the chart
variables. There is a parabolic motion $U$ and a `Reference` for its
marginal, the measure on the Levi quotient times the radical including
the volume of the compact subgroup. Denote the selected reference
region by $L$.

`Reference.Along` requires the following for each $\omega$.
The raw norm is measurable in the chart variable for every parameter.
For shifts $b$ sufficiently near one in general position this norm
matches a function $g_b$ on the reference marginal over $L$ in the
sense of `Reference.Matches`. The functions $g_b$ are measurable for
all $b$. A height gallery starts at the reference parabolic and its
terminal height gives $g_b$ over $L$ as in `HeightGallery.terminal`,
with the identity as coordinate map. Each step satisfies
`HeightGallery.step` for a motion with the same Jacobian parameter,
ambient quotient measure and moving ambient point. Its character
is one of the specified primitive wall parameters $\psi_{r_i}$ and
its natural exponent is $d_i$. For each index $j$ the sum of $d_i$
with $r_i=j$ is the order for $\omega,j$ in the extremal data.

## Consequences

`TriangularOutputStatement` supplies `Denominators`. Apply
`GalleryMassStatement` directly to the reference marginal to obtain
`PositiveMass` on $L$ for
$$
  \left(\prod_i |\psi_{r_i}(b)-\psi_{r_i}(b)^{-1}|^{d_i}\right)g_b.
$$
Here the absolute value is the field norm used for the vectors.
Collecting the repeated indices gives the norm of `V.factor` as the
multiplier. The matching identity thus holds for the corrected norm
as well. `DensityPositiveStatement` transfers this mass bound to
the compact set in the Haar chart. This is `Mass` and hence gives
`Bounds` by `OrbitMassStatement`.

Finally for any `Presentation` of a moving orbit in the given ambient
space with the given stabilizer, assuming `Presentation.Heights` for
these same vectors, `DensityPresentationStatement` gives a
`MovingOrbit.Piece` for its specified quotient measure. No inverse of
the unipotent parametrization is required.
