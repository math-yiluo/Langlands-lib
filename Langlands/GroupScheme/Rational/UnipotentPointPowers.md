# Positive powers on affine points of unipotent groups

Let \(U\) be an affine, locally finite type unipotent group scheme over a
characteristic-zero field \(k\). The proposition `UnipotentPointPowersStatement`
says that for each positive integer \(n\), there is a morphism \(q:U\to U\)
over \(k\) such that postcomposition with \(q\) inverts the \(n\)th power map
in both directions on \(U(R)\), for every commutative \(k\)-algebra \(R\).
The theorem `unipotentPointPowers` proves this proposition.

The proof uses `affineLinearEmbeddingStatement` to choose a closed
representation \(U\to\operatorname{GL}_m\). The matrix \(M\) of each affine
point satisfies \((M-1)^m=0\) by
`pointMatrix_sub_one_pow_eq_zero_of_isUnipotent`, transported from global
sections to the test algebra. The finite binomial expansion in
`UnipotentPowerPolynomial` then gives an invertible matrix over \(R[t]\).
Specializing the parameter \(t\) to a nonnegative integer \(j\) gives
\(M^j\), a point of the closed subgroup. Every regular function vanishing on
the closed subgroup therefore evaluates on the polynomial point to a
polynomial that vanishes at all nonnegative integers. The interpolation
lemma in `UnipotentPowerPolynomial` forces this polynomial to be zero,
so `exists_comp_eq_of_evaluation_eq_zero` factors the point through \(U\).

Specializing the resulting \(R[t]\)-point at \(1/n\) gives a preimage under
the \(n\)th power by the first matrix inverse identity. The second matrix
identity and injectivity of the closed representation give uniqueness.
Taking the root of the universal point in an affine presentation of \(U\)
gives \(q\). Precomposition with any affine point preserves powers and
therefore transports this universal root to the unique root of that point.

If \(R\) is a topological \(k\)-algebra, the point group carries the evaluation
topology. Its group operations are continuous, and postcomposition with
\(q\) is continuous because each regular function on the target pulls back
to a regular function on the source. Thus
`IsUnipotent.exists_powHomeomorph_affinePoints` gives a homeomorphism
realizing the \(n\)th power.
