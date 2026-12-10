# Semisimplicity in the regular geometric charts

`regularChartSemisimple` shows that separability of all the geometric
characteristic polynomials implies diagonalizability by a similitude over
\(\overline{\mathbf Q}_p\). This supplies the semisimplicity input of
`StableOrbitalMatchingAt` for a regular point.

The proof uses the roots of the characteristic polynomial to form a
diagonal matrix and uses conjugacy of matrices with the same separable
characteristic polynomial to choose a diagonalizing basis at one label
of each CM pair. The inverse reversed transpose at the other label
ensures that the assembled conjugator has multiplier one. In the
conjugated point, the other component is the reversed transpose of the
inverse of the first component, times the multiplier, so it is diagonal
as well.

This is the passage from the regular case to the semisimplicity
condition used in the stable orbital matching of Kottwitz,
*Invent. Math.* **108** (1992), §§3 and 5, pp. 658–663.
