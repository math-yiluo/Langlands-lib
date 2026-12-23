# A common section for the real plane projections

`planeFactorProjection` evaluates the inverse of an isometry at the specified
plane vector after scalar extension. Equality of projections of $g,h$ is
equivalent to $gh^{-1}$ lying in the stabilizer. This description of the
fibers follows directly from inverse evaluation. `planeProjection_prod`
identifies the two projections together with the adelic projection.

Let $Q$ denote `realPlaneBlock` for symmetric diagonal coefficients. At
parameters $(x,w,y)$ with $w$ skew and $y$ a unit, `realPlaneSection` is the
inverse of the shear with parameters $(x,w-Q(x)/2)$ followed by the scale
with multiplier $y$. The trace condition for `planeShear` follows from the
symmetry of $Q(x)$. The resulting section is independent of the level and
continuous by the two evaluation formulas for an isometry and its inverse.

For $b$ equal to minus half the rational level, `planeFactorProjection_section`
identifies the projected section with `realPlaneChart`. This chart is an
embedding because one can read off the block coordinate, the hyperbolic skew
coordinate and the underlying value of the unit. `hyperbolicLast_value_skew`
recovers every point of that level with invertible middle coordinate.
Since the units are open, the projection of a sufficiently small neighborhood
of the section stays in the chart.

`map_nhds_realPlaneTube` now applies `map_nhds_orbitProduct` to any family
covering the stabilizer neighborhood filter at the identity. For a continuous
stabilizer family, `isOrbitTube_realPlane` uses the same section to realize
the orbit measure defined in `HermitianExtendedMeasure` as the pushforward
required by `IsOrbitTube`.
