# Rational reference pairs in the cyclic norm resolution

`SimilitudeTorus.cyclicNormResolution` proves `CyclicNormResolution`.
The motivating calculation is L. Clozel, *The fundamental lemma for
stable base change*, Duke Math. J. **61** (1990), pp. 285–286,
(6.6)–(6.11). Here the proof works directly with the map $q$ given
by the quadratic or higher degree norm divided by a scalar.

1. `SimilitudeTorusCyclicDescent` supplies Hilbert 90 and fixed unit
   descent for the ambient group and the fixed-algebra units over both
   the rational and adelic test algebras.
2. `isAmbientCyclicNorm_iff` separates the ambient norm into a determinant
   norm over the centralizer field $P$ and a scalar norm over $k$.
   For the former, `fixedNormLift` identifies $P\otimes_k k$ with $P$,
   uses the cyclic Hasse norm theorem for the field $P\otimes_k L$ via
   `exists_norm_of_adelic_tensorNorm`, and transports the result back by
   naturality. For the latter, `scalarNormLift` identifies the adelic
   tensor norm with the idèle norm and uses the cyclic Hasse norm theorem
   for $L/k$. Combining both solutions gives the rational lift $x_0$.
3. By naturality of $q$, the cyclic product of $q(x_0)$ is the image of
   $q(g)=1$. Hilbert 90 gives $q(x_0)=d_0/\sigma(d_0)$. This produces
   a parameter in the fixed-algebra units without assuming a rational
   representation of the corresponding Gram form.
