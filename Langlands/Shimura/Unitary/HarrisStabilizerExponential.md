# The exponential of the Harris stabilizer

`harrisStabilizerExp` restricts `harrisExpCurve` to the stabilizer
`harrisKInfinity`, for a real tangent whose matrix at the distinguished
place commutes with the signature matrix. Its matrix entries are those of
\(\exp(tX_i)\), and its multiplier is \(\exp(tX_0)\), where \(X_0\) is the
real multiplier coordinate of the tangent. The exponential commutes with
the signature matrix because the tangent does. The curve has tangent \(X\)
at zero, and exponentials of real multiples of the same matrix satisfy the
one-parameter group law.

`exists_harrisStabilizerExp_eq` proves, for positive matrix rank, that each
element \(k\) of the matrix stabilizer is attained at \(t=1\). The stabilizer
splitting writes \(k=ru\), where \(r>0\) is the positive square root of the
multiplier and \(u\) belongs to the norm-one compact group. The matrices \(u_i\)
are unitary. At the distinguished place \(u_i\) commutes with the signature,
and at every other place the signature is the identity. Applying
\(z\mapsto \mathrm{i}\arg z\) to the finite spectrum of \(u_i\) gives a
skew-Hermitian logarithm \(Y_i\). Both \(u_i\) and its adjoint commute with
the signature, so `Commute.cfc` shows that \(Y_i\) does too.

For \(c=\log r\), take \(X_i=Y_i+c\,1\) and \(X_0=2c\).
The skew adjoint terms cancel in the real-form equation. The scalar term
commutes with \(Y_i\), giving \(\exp X_i=ru_i\), and the multiplier of the
exponential is \(\exp(2c)=r^2\).

`CentralSimpleUnitaryData.archimedeanPair_hasTangentOneParameterSubgroups`
transfers the subgroup to the actual Harris centralizer by the group chart.
`CentralSimpleUnitaryData.archimedeanPair_tangent_of_matrix_tangent`
transfers any matrix tangent curve by the inverse charts. The Lie chart
identifies the real forms. The proof assembles the derivatives of the matrix
entries and applies the inverse real algebra chart followed by a real
linear functional. This gives the derivative required by `archimedeanTangent`.

The stabilizer is the centralizer of the Shimura homomorphism in
Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties* (1992), §1, p. 654. The exponential construction uses the Harris
matrix model and its positive-scalar splitting in `HarrisUnitaryCentralSplitting`.
