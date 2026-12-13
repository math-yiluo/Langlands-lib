# Twisted conjugation of the fixed group

Let $T$ be the tangent action of a group scheme automorphism $f$. Suppose the
only vectors with $(T-1)^2x=0$ are fixed. The restriction of $T-1$ to its
image is injective and hence surjective by finite dimensionality. Consequently
every vector is a sum of a fixed vector and one of the form $(T-1)c$.

The fixed subgroup is represented by a closed subgroup, smooth by Cartier's
theorem in characteristic zero. In the two regular charts on the ambient group
and this subgroup, consider $(a,b)\mapsto a^{-1}b f(a)$. The calculations with
`liftFamily` show that forming dual-number tangents respects postcomposition
and inversion. The derivative is therefore $(c,u)\mapsto -c+u+Tc$ in additive
notation. Every fixed tangent lifts to the fixed subgroup by representability
on dual numbers and injectivity on ordinary points. The decomposition above
now gives the surjective tangent condition in `SimilitudePointChart.map_nhds`.
Restricting both parameters to neighbourhoods of the identity proves
`similitudeFixedOpen_of_tangent`.
