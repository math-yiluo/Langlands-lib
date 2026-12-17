# Quotient by the image of a map of jet groups

The construction here works with any homomorphism $f:G\to H$ of smooth
affine groups over a field, with $H$ commutative. For finite jets it supplies
the algebraic group used to compare positive loops. `Jets.exists_quotient`
gives a smooth affine commutative group $Q$ and a smooth surjection
$\pi:H\to Q$ killing $f$. A point killed by $\pi$ comes from $G$ after
a faithfully flat extension of its coefficient algebra.

The `AffineHomImage` factorization gives a smooth closed image $I$ and a
faithfully flat locally finitely presented map $G\to I$. Since $H$ is
commutative, the image is normal. The affine normal subgroup quotient by
$I$ is smooth as a quotient of a smooth group, and the smoothness of $I$
makes the projection $\pi$ smooth as well. Its scheme-theoretic kernel is
$I$, which gives the assertion about points by lifting them along $G\to I$.

`Jets.lift_ff` constructs the requisite extension for an affine fppf
quotient by pulling back the quotient map along the given affine point.
The pullback is affine, so the projection comes from a single faithfully
flat algebra map. Local finite presentation implies that a Noetherian
input yields a Noetherian extension. This also applies to lifting along
$\pi$ itself.
