# Splitting the elliptic discriminant

This internal determinant calculation extends the argument in
`CompactCartanDiscriminant` to the setting of Wallach, *Real Reductive Groups I*
(1988), §§7.4.3–5, pp. 244–247. Put
\(\mathfrak p_0=\mathfrak p\cap\operatorname{Lie}({}^0G)\).
`zeroPolarDet` is the continuous function on the maximal compact subgroup
obtained by taking the determinant of \(1-\operatorname{Ad}(k)\) on this space.

The direct sum decomposition into compact and polar parts restricts to the
Lie algebra of the zero group since the compact part already belongs to that
Lie algebra. The Cartan subspace lies in the compact summand. Passing to the
quotient by that subspace therefore gives the product of the compact quotient
and \(\mathfrak p_0\). In these coordinates the operator
\(1-\operatorname{Ad}(t^{-1})\) acts separately on both factors. Taking its
determinant and using the zero group discriminant formula gives
`weylDiscriminant_eq_ellipticCompactDenominator_mul`, with the polar determinant
evaluated at the inverse Cartan element.
