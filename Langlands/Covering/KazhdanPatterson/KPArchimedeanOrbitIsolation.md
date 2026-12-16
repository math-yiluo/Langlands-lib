# Archimedean isolation of a rational conjugacy class

`Langlands.TraceFormula.kpArchimedeanOrbitIsolation` proves
`KPArchimedeanOrbitIsolationStatement` for $\mathrm{GL}_n$ over a number field.
Fix the split torus and morphism used to decompose the adelic group into a
positive factor and a norm-one factor. Fix a regular semisimple rational point
$q_0$ with archimedean component $g_0$, and a compactly supported locally
constant test $b$ at the finite adeles. Assume that pairing $g_0$ with any
point of the closed support of $b$ gives a norm-one adelic point.

There is a nonnegative real-valued smooth compactly supported archimedean
kernel $a$, strictly positive at $g_0$, with the following property for every
measure on the positive factor. If the average of $a\otimes b$ along that
factor is nonzero at a norm-one conjugate of a rational point, the rational
point is conjugate to $q_0$ by a rational point. The result permits complex
finite tests and makes no assertion of nonvanishing of the average.

## Derivation

The proof combines discreteness of the principal adeles with the norm-one
decomposition. In `kpOpenRationalCut`, the lower $n$ coefficients of all
rational characteristic polynomials different from that of $q_0$ form a
closed set in adelic coefficient space. Indeed they belong to a finite
product of copies of the closed discrete subgroup of principal adeles.
The complement pulls back to an open set containing the whole fiber over
$g_0$, since the map from the field to the infinite adeles is injective.
Conjugation preserves the coefficients. Separability and
`BaseChange.exists_matrix_conj_of_charpoly_eq_of_separable` then turn
equality of characteristic polynomials into rational conjugacy.

Pull the open set back along pairing followed by projection to the norm-one
factor. This projection fixes the prescribed fiber over the support of $b$.
The generalized tube lemma gives one archimedean neighborhood valid across
that compact support. `kpKernelInOpen` translates a normalized compact smooth
kernel into this neighborhood. A nonzero average has a nonzero integrand at
some positive translate. Projecting that translate back to the norm-one
factor recovers the conjugate in question, to which the open-set argument
applies. The final step transports conjugacy through the rational matrix
equivalence and the rational diagonal homomorphism.
