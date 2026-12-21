# The splitting quotient and regular parameters over an unramified field

Let $K/F$ be the finite unramified field of a `PrimeDescent.UnramifiedStage`.
Identify $F^{\rm sep}$ with $K^{\rm sep}$ by the chosen $K$-isomorphism
$j$, where the latter closure has its compatible $F$-algebra structure.
Write $r(\tau)=j^{-1}\tau j$ for restriction to the lower absolute Galois
group. This is the map `scalarRestriction` used for toral charts.

## The quotient

Suppose $[K:F]\equiv 1\pmod{|\Gamma|}$ and $\pi$ is an unramified
quotient with group $\Gamma$. The projection of `quotient` is $\pi r$.
Indeed, scalar restriction and conjugation are continuous for the Krull
topologies, so its kernel is open. Under $j$ the inertia fixed field of
$F$ embeds in the inertia fixed field of $K$ by the maximal unramified
compositum theorem. Consequently $r$ maps upper inertia into lower
inertia. Finally each $\sigma^{[K:F]}$ lies in the image of $r$ by
`scalarRestriction_pow`. Its value under $\pi$ is $\pi(\sigma)$ by the
degree congruence and the order of the finite group. This gives
surjectivity. `quotient_compatible` records the simultaneous compatibility
on the field and on the quotient.

## Parameters

Postcompose a toral representative $X$ with $j$ on values. A Weyl relation
between two such representatives holds exactly when it held before,
by injectivity and commutation with precomposition. Regularity is
preserved because nonzero root coordinates stay nonzero. To check
rationality on any representative of the new orbit, pull it back by
$j^{-1}$. The lower fixed orbit condition at $r(\tau)$ then gives the
upper one at $\tau$. This constructs `parameter`, and `parameter_rep`
lets us compute it with any chosen representative.

The order comparison for spectral valuations on the two closures,
applied to a coordinate and one, proves equivalence of nonnegative
additive valuations. Checking on a single representative therefore gives
`parameter_integral_iff`, with no regularity requirement on its reduction.
The image under root induction keeps the same vector, and restriction
precomposes it with a character lattice isomorphism. Both operations
commute with applying $j$ to values, proving `parameter_image` and
`parameter_restrict`.
