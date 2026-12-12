# The power-basis Hermitian form for a regular representation

Let \(b\) be a power basis of a nonzero commutative \(k\)-algebra \(B\), where \(k\) is a field. The matrix `powerBasisTopCoefficientGram` represents \((x,y)\mapsto \lambda(xy)\), where \(\lambda\) reads the coefficient of the highest basis power. Its \((i,j)\) entry is zero for \(i+j<\dim_k B-1\) and one for \(i+j=\dim_k B-1\). Multiplying it on the left by the antidiagonal matrix gives an upper triangular matrix with diagonal entries one. Thus `powerBasisTopCoefficientGram_det` identifies its determinant with the determinant of the antidiagonal matrix. The identity \(\lambda((ax)y)=\lambda(x(ay))\) gives `powerBasisTopCoefficientGram_leftMul`.

Suppose \(L/R\) is a separable quadratic extension of a nonarchimedean local field, \(k\) embeds in \(R\), and \(2\ne 0\) in \(L\). The form on \(L\otimes_k B\) with the same Gram matrix is Hermitian for the conjugation of \(L/R\). The determinant equality gives a congruence with `maxWittGram` by `exists_congruence_of_det_ratio_norm`. The resulting faithful \(L\)-algebra representation in `exists_powerBasis_unitaryRegularRepresentation` carries conjugation on the left tensor factor to `maxWittAdjoint`. The theorem expresses this compatibility on pure tensors.

## Origin

The coefficient pairing is the regular-representation construction from the power basis. The proof uses the localized Hermitian determinant criterion in `UnitaryLocalDeterminant` and the adjoint transport in `HermitianCongruence`.
