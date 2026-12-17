# Finite fiber sums for level smoothing

In `Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly`, suppose the
proper surjection $q:G\times B\to E$ has finite kernel $Z$. For functions
$f$ and $g$ on the two factors, `fiberSum` at $y$ is the sum of
$f(i_1a)g(i_2b)$ over $i\in Z$ for a lift $(a,b)$ of $y$.
`fiberSum_apply` proves independence of this lift by right translation in
$Z$. The sum inherits compact support and continuity from the factors by
`fiberSum_compact` and `fiberSum_continuous`. Its support lies in the image
of the product of the closed supports, and continuity can be checked after
pullback along the closed quotient map.

For continuous integrable factors and a continuous isometric action,
`fiberSum_integral` identifies the integrated action on this sum multiplied
by the product Haar conversion factor `q.scale` with $|Z|$ times the
iterated action, first by $f$ and then by $g$. Indeed, push product Haar
through $q$. Each term after pullback gives the same integral by left
invariance under its kernel element. Fubini and the representation law
identify that integral with the iterated one.

`levelSmoothing_of_fiberSum` takes $f$ to be the initial member of a scaled
power family and $g$ a normalized compact open subgroup indicator. Suppose
that on a closed invariant subspace any operator agreeing there with the
ambient integral for this sum is Hilbert–Schmidt, at every such level.
The integral of the restricted action agrees by commuting inclusion with
the integral. Applying the preceding identity on the subspace and dividing
by the nonzero kernel order gives `HasLevelSmoothing`. This internal
argument allows the two factors to share a finite coefficient group.
