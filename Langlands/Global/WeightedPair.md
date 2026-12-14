# Weighted joint laws from scaling on clopen rectangles

For an observable $p:Z\to E^2$, a measure $ξ$ and a complex test $f$,
`weightedPair` is the pushforward by $p$ of $ξ$ weighted by the positive
part of $\operatorname{Re} f$. Write $η$ for this measure. Assume that
$E$ is second countable and zero-dimensional with its Borel structure,
$p$ is measurable and $f$ is integrable with nonnegative real part.

Let $ρ$ be a finite measure on $E$. Suppose for each clopen $B$ there is
a complex constant $C_B$ with
$$\int_{p^{-1}(A\times B)} f\,dξ=ρ(A) C_B$$
for every clopen $A$. Then `weightedPair_product` gives
$$ρ(E)η=ρ\otimes (\mathrm{pr}_2)_*η.$$
Indeed, taking real parts gives the scaling law for $η$. Applying it to
$A$ and to the whole space gives the identity on clopen rectangles.
These form a topological basis and a generating π-system, so finite
measure uniqueness gives the result.

`ae_of_weightedPair` assumes in addition that $ρ(E)>0$ and that $ρ$ and
the unweighted second marginal are absolutely continuous with respect to
an s-finite measure $μ$. Absolute continuity passes to the weighted second
marginal and then to the product. Pulling back along $p$ and using
`ae_withDensity_iff'` transfers every $μ\otimes μ$ almost-everywhere
property to $ξ$-almost every point with positive real weight. This is a
measure-theoretic consequence of scaling, useful for the local formula in
`HermitianPlaneScaling`.
