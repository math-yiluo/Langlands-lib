# Rational lifting of adelically realized norm and multiplier values

For number fields \(k\subset F\), `numberFieldAdeleTensorAtPlace` is the composite
\(F\otimes_k\mathbb A_k\to\mathbb A_F\to F_v\) at a place \(v\) of \(F\).
On \(1\otimes a\) for \(a\in k\) embedded diagonally in \(\mathbb A_k\), it
agrees with the field embedding \(k\to F\to F_v\).

Let \(E/F\) be quadratic and let \(B\) be a central simple \(E\)-algebra with a
unitary involution. Consider the reduced norm and multiplier map on similitudes
with multiplier restricted to the base field \(k\). The theorem
`exists_restrictedNormMultiplier_of_adelic` shows that a \(k\)-point of the
target whose diagonal image lifts over \(\mathbb A_k\) lifts over \(k\).

The proof identifies the norm coordinate with an element of \(E^\times\) by
collapsing the two scalar tensor products. At every place of \(F\), evaluation
preserves the extended multiplier and the relative reduced norm by
`relativeNorm_naturality`. These local equations allow
`exists_normMultiplier_of_local` to produce a unit of \(B\) with both
prescribed invariants. Its tensor with \(1\) gives the desired similitude over
\(k\), with the original multiplier in \(k^\times\). The two rational
specializations apply this argument over the fixed field of the center, using
the common target for a second-kind involution and its hermitian twist.
