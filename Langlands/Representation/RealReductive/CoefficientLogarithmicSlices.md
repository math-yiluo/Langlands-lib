# Affine logarithmic slices of coefficient expansions

For an affine slice \(x \mapsto Lx+T\) of the split component,
`affineLogarithmicWeight` gives the coordinates of the restriction of the
normalized exponent \(\nu-\rho\) to \(Lx\). Evaluation in these coordinates
recovers \((\nu-\rho)(Lx)\).

On the slice, affine substitution into the original polynomial preserves the
degree bound. The factor \(\exp((\nu-\rho)(T))\) multiplies the resulting
polynomial. Absolute convergence on a product of open half-lines permits
regrouping by the sliced weight with `LogarithmicPolynomialRegrouping`.
The fiber formula holds on the entire real slice, and a nonzero regrouped
coefficient requires an original exponent over that weight.

This is the affine restriction and regrouping used in comparing the chamber
and face expansions in Casselman and Miličić, *Asymptotic behavior of matrix
coefficients of admissible representations*, Duke Math. J. 49 (1982), §6.
