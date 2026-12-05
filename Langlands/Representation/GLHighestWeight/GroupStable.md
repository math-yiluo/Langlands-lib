# Stability under right translation

`subst_mem_lieSpan` establishes stability of the rational Lie span under
substitution by any family of rational matrices. On a curve through the
identity in a single factor put \(R_T=\operatorname{subst}(1+TE_{ab})\).
Differentiation on the polynomial variables gives
\[
(1+[a=b]T)\,\frac{d}{dT} R_T(p)=R_T(D_{E_{ab}}p).
\]
This is `curve_derivative`. Comparing coefficients recursively expresses
the coefficient of \(T^{k+1}\) in terms of coefficients at \(k\) for \(p\)
and \(D_{E_{ab}}p\), dividing by \(k+1\). The constant coefficient is \(p\).
Thus all of the coefficients belong to the Lie span when \(p\) does, and
evaluation at any rational parameter preserves the span.

Mathlib's matrix decomposition into transvections and a diagonal matrix
then gives stability in one factor. The diagonal matrix is a product of
the diagonal elementary curves evaluated at the diagonal entries minus
one. Multiplication and induction over the factor index give stability for
the full family.
