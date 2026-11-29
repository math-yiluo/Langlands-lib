# Test-function averaging on a product with principal fibers

Let \(j:H\to G\) be a homomorphism of topological groups and a closed
topological embedding. Assume \(G\) and \(Y\) are locally compact,
Hausdorff and totally disconnected, \(X\) is Hausdorff, and \(H\)
carries its Borel measurable structure. Suppose \(H\) acts jointly
continuously on \(Y\) by homeomorphisms \(\beta(h)\), and
\(\pi:G\times Y\to X\) is a continuous open surjection whose fibers
are the orbits of \((g,y)\mapsto(gj(h),\beta(h^{-1})y)\).
For each supplied left Haar measure on \(H\), `principalProductAveraging`
gives a surjective complex-linear map on Schwartz–Bruhat tests from
\(G\times Y\) to \(X\). Its value at \(\pi(g,y)\) is the integral of the
original test on that parametrized fiber.

Closedness of the embedding gives a compact bound for the integration
variable when \(g\) ranges over a compact set. A compact-neighbourhood
argument gives a single neighbourhood of \((g,y)\) on which the
integrand is constant in \((g,y)\) for all integration variables in
that bound. The fiber integral is therefore locally constant upstairs.
Left Haar invariance makes it constant on the fibers, and openness of
\(\pi\) makes the descended test locally constant. Its support is
contained in the compact image of the original test's support.

For any point of \(X\), the characteristic test of a compact clopen
neighbourhood of a lift has strictly positive fiber integral there and
nonnegative fiber integral everywhere. A finite sum of these tests has
nonzero fiber integral on the support of a prescribed target test.
Dividing the target test pointwise by that integral and multiplying
upstairs by its pullback along \(\pi\) gives a preimage of the target.

This is a Haar averaging construction for the fibers of the Lie algebra
conjugation map used in semisimple descent. Harish-Chandra,
*Admissible invariant distributions on reductive p-adic groups*
(AMS, 1999), Lemma 3.9, printed pp. 23–25, uses a surjective test
pushforward in the same descent step.
