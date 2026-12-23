# Comparing lengths on a finite-length category

Let $F,D$ be functors from smooth complex representations of $G$ to smooth complex representations of $H$. Suppose both carry short exact sequences of finite-length objects to short exact sequences. If the lengths of $F(X)$ and $D(X)$ agree on every irreducible $X$, then `imageLength_eq_of_irreducibles` gives equality on every finite-length $X$. The lengths of the images may be infinite.

At zero, apply each functor to the pair of identity arrows. Exactness of the resulting pair of identities forces the image to vanish. For a nonzero reducible $X$, choose a proper nonzero subrepresentation. Its length and the length of its quotient are positive and sum to the finite length of $X$, so both are strictly smaller. Induct on this length and add the image lengths using the short exact sequence of the subrepresentation and quotient.

When $D(X)$ has finite length and $f:F(X)\to D(X)$ is surjective, `isoOfLengthComparison` gives an isomorphism with forward arrow $f$. Additivity of length on the kernel sequence and cancellation of the finite length of $D(X)$ give length zero for the kernel. Hence $f$ is both monic and epic in the abelian category of smooth representations.

This elementary reduction serves the finite-length Jacquet comparison for AGIKMS v3, Theorem B.2.3(5), pp. 158–159. It uses no structure of parabolic subgroups.
