# Constructing a common Euclidean metric

`rationalApartmentMetric` proves `RationalApartmentMetricStatement` by
applying the weight polynomial construction of `CocharacterWeight` to a
faithful matrix representation. Choose $m>0$ such that $θ^m$ is inner after
extension to the algebraic closure. For a cocharacter $c$ let $P(c)$ be the
trace of the representation on the universal Laurent point of $c$.
Conjugation over the algebraic closure gives $P(θ^m c)=P(c)$ by
`weightPolynomial_eq_of_conj`. Thus the sum of $P(θ^j c)$ for $0\le j<m$ is
unchanged by $θ$, by cancelling the two end terms of the shifted sum.
`orbitWeight_innerIso` gives invariance under rational conjugation as well.

The sum of squared weights read from this polynomial defines a function $Q$
on cocharacters. On the specified split torus, `exists_bilinForm` supplies
a symmetric positive definite bilinear form $β$ with diagonal $Q$ on the
lattice. An inner product preserving linear map to a Euclidean space is
injective by positive definiteness. Orthonormal coordinates on its image
give the required linear equivalence $e$.

The normalizer preserves $β$ by `bilinForm_normalizerAction`. The rational
representatives and integral coroots from `relativeRootReflectionExistence`
then allow `isRootSet_charVectors` to establish the root axioms for the
vectors representing evaluation by relative roots. Surjectivity of $e$
ensures that the inner product identities characterize these vectors uniquely.
Finally, pulling back $β$ under the torus automorphism in the statement
leaves its diagonal unchanged on every cocharacter by the two invariances of
$Q$. Polarization and linear extension (`bilinForm_eq_of_tmul`) give the
claimed isometry.
