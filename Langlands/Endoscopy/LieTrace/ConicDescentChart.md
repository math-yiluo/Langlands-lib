# Isometric charts and the distribution on a transverse space

`ConicDescent.chart` is a local product argument for the dimension drop in
[`ConicDescentStatement`](ConicGermReduction.md). It uses the strict derivative
method of [the transverse chart](../LieKernel/CartanSliceChartProof.md), in
coordinates making the derivative the identity. Both factors $P,H$ have
proper ultrametric norms and the product has the maximum norm. Write $T$
for the distribution on the product and $\mu,\nu$ for additive Haar measures.

Assume the chart $q$ fixes $(0,y)$, has strict derivative the identity at
zero and satisfies $q(p,y)=g_p(0,y)$ for all sufficiently small $p$ and all
$y$. The $g_p$ are isometries acting by homeomorphisms and preserving $T$.
On a sufficiently small closed ball the strict derivative estimate has
relative error less than one, so the ultrametric inequality makes $q$ an
isometry there. By `Analysis.local_map_restrict_eq_of_hasStrictFDerivAt`
it maps the ball onto itself and preserves the restricted product measure.
Extending by the identity gives a global measure-preserving isometry $Q$.
For pairs on opposite sides of the boundary the distance equals the larger
of the two norms, so this extension is still isometric.

Let $W=(Q^{-1})_*T$. Work inside a closed ball $U\times V$ small enough for
these identities. For $f$ supported in $V$ the value
$W(1_{p+B_r}\otimes f)$ is independent of $p\in U$ once $r$ is small enough
that $f$ is constant on balls of radius $r$. Indeed, by
`Tempered.ShellDescent.cosets` it suffices to take $f$ to be a ball test
of radius $r$ centered at $y\in V$. The product test is a ball test for
the maximum norm. Its image by $Q$ is the image by $g_p$ of the ball at
$(0,y)$, which proves the equality by invariance. The positive period of
any test follows by compactness of its support and local constancy.

For any $a$ supported in $U$, choose a common radius for $a,f,1_U$. The
previous equality and translation invariance of Haar give the same ratio
of distribution value to integral in the first factor on all these balls.
Applying the coset lemma to $a$ and $1_U$ gives

$$ W(a\otimes f)=\left(\int a\,d\mu\right)D(f),\qquad
 D(f)=W(1_U\otimes f)/\mu(U). $$

If $D$ has integrable density $d$ near zero, then $1_U(p)d(y)$ represents
$W$ near zero. The integral factors on product balls and the coset lemma
extends equality to all tests supported in a small box. Transport by $Q$
gives density for $T$ at zero. The module also records how density transports
under homeomorphisms and scalar multiplication of distributions.
