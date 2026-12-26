# Grouping a product with a root correction

`correctionProduct` proves `CorrectionProductStatement`. Write a face as
the roots positive on $q\in a$. The restricted roots of the face have
strictly positive pairing with $q$. Those of a chamber $S$ in its Levi have
zero pairing with $q$. Consequently their images under restriction are
disjoint, and the correction at $Q\cup S$ is exactly $r_Q r_S$.

The common factor $r_Q$ never vanishes, so wall agreement of the family on
$Q\cup S$ implies wall agreement of $r_S$ inside the Levi. Smoothness
follows directly from the exponential products. In the chamber sum the
common factor can be taken outside the sum. It tends to one at zero and
hence drops out of the regular limit. This also applies when each term is
multiplied by the restriction of a second family.

Use `realProduct` to expand the spectral value of the product. For each
face the surviving correction is `leviCorrection` since its Levi roots are
precisely the roots with zero projection to the face space. The fiber of
the face-space map at $L$ is the set of parabolics with Levi space $L$.
The second part of `realProduct` sums the prime coefficients over that
fiber. Applying this expansion again inside a face gives the restricted
formula.
