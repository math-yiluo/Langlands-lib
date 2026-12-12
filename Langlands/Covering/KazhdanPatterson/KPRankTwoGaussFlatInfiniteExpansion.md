# The archimedean part of the flat Whittaker expansion

The infinite factors of the Whittaker product in Kazhdan and Patterson,
*Metaplectic forms*, §II.2, p. 120, must be compared with the infinite
weights in the Gauss calculation in §II.3, pp. 129–134. This module makes
that comparison at the diagonal with entries \(X,1\), for a nonzero
rational scalar \(X\) and a totally imaginary field.

`GaussComplexFamilies` collects the polar parameters and flat sections at
every infinite place. The complex coordinate uses the usual volume measure,
transported to the completion by the inverse complex coordinate map.
`gaussComplexMeasure_isAddHaarMeasure` verifies the Haar property by the
continuous additive equivalence. Given a continuous inducing character and
continuous additive character, `nonempty_gaussComplexFamilies` chooses the
sections by `exists_gaussComplexFlatFamily` with the phase scaled by the
image of \(X\). The product `GaussComplexFamilies.factor` of the resulting
Jacquet integrals is entire in the two complex deformation parameters by
the product rule for Fréchet derivatives. At zero each factor is nonzero.

For each rational diagonal index, `gaussFlatInfiniteJacquetProduct` writes
the product of infinite local integrals as the product of three quantities.

* The local weights of the rational index multiply to its infinite weight.
* The weights of the Weyl conjugates of the fixed diagonal, including the
  Jacobian factors \(|X|_p^{m_p}\), give a unit \(W\) independent of the index.
* The remaining factor is `GaussComplexFamilies.factor`.

The proof uses the shift of the complex test vectors under flat deformation
and the local rational-diagonal Jacquet formula. To prove that \(W\) is
nonzero, `exists_gaussInfiniteWeight` projects the conjugates to the
permuted diagonal matrices. At infinity every diagonal coordinate belongs
to the inducing torus, so the weights take values in the units. The
Jacobians are nonzero since the ratio of diagonal entries is nonzero.
