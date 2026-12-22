# Orthogonality of Levi slices

Let $S$ and $T$ be tuples of cuspidal realizations for the same block sizes $d_j+1$ over a number field with compact additive adele quotient. Suppose that at some index $i$ the classes of $S_i$ and $T_i$ differ and both are trivial on the split centre. For a section $\varphi$ of $T$ and a section $\psi$ of $S$, `inducingLeviPairingAt_zero` gives

$$
\int_{M(F)\backslash M(\mathbb A_F)^1}
  \varphi(mk)\,\overline{\psi(mk)}\,dm=0
$$

at every standard compact point $k$, with the standard block Levi inclusion understood. The assumptions on classes and the split centre concern only the chosen index.

## Passing to one coordinate

`quotientCoefficient` evaluates the continuous representative of a realized form at the matrix of the chosen norm-one quotient representative. It uses `OperatorRealization.coefficientEvaluation` so that vector addition and scalar multiplication give the corresponding operations on functions.

`blockLeviNormOneQuotientEquiv` identifies the quotient with a product of block quotients. For an element of `blockCoefficientSpan`, fixing all coordinates other than $i$ gives a single `quotientCoefficient` for the $i$-th realization. The proof proceeds by span induction. On a product, `datumCoefficient_on_blockQuotient` from `GeneralLinearBlockLeviPairingDetection` identifies the two choices of representatives by rational invariance. The other factors multiply to a scalar, which is absorbed into the vector at $i$. Vectors add and scale in the remaining induction steps.

## Vanishing of the integral

All block determinant norms equal one on the norm-one Levi. Hence the half character is one and the section slices equal their normalized matrix slices. The definition of `IsCuspidalDatumSection` places these normalized slices in the respective spans. The integral in coordinate $i$ vanishes for every choice of the other coordinates by `normOneRationalPairing_eq_zero`. Fubini gives zero for the product measure in the integrable case. In the nonintegrable case the Lean integral is zero by convention, so this argument does not assert convergence. Finally `blockLeviNormOneProductMeasure` identifies the quotient measure with a positive multiple of the product measure in these coordinates, preserving the vanishing.
