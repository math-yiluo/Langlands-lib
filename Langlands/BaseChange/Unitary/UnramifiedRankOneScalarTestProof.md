# The scalar test for a reflection

Fix a unitary unramified character \(\chi\) and a reflection \(s_i\) stabilizing it.
The reduction `unramifiedRankOneScalarTest_of_uniform` compares any normalized
self-intertwiner \(A\) for \(s_i\) with the operator given by
`unramifiedUniformSelfIntertwinerExistence`. Using the flat section witnessing the
normalization of \(A\), uniqueness of the limit gives equality on the compact subgroup
for every input vector. The Borel Iwasawa decomposition and the covariance of induction
extend the equality to the entire group. This proves uniform normalization of \(A\),
so the uniform scalar test applies directly to \(A\) in both directions.

Keys, *Reducibility of unramified unitary principal series and class-1 representations*,
§§2–3, printed p. 399, identifies the scalar reflections. The condition `RankOneScalar`
requires the value at the coroot translation to be \(1\) in a reduced direction and
\(1\) or \(-1\) in a multipliable direction. The spherical factors are those of Casselman,
*The unramified principal series of p-adic groups I. The spherical function*,
Theorem 3.1, printed p. 397.
