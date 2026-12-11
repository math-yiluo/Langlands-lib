# Monomial relations of diagonal complex subgroups

For a subgroup \(H\) of \((\mathbb C^\times)^\iota\) with \(\iota\) finite, `diagonalRelations H` is the integer submodule of exponents \(a\) whose monomial \(x^a=\prod_i x_i^{a_i}\) equals \(1\) on \(H\). The exponent operations correspond to multiplication and integer powers of the monomial values.

The theorem `eval_eq_zero_of_diagonalRelations` shows that every point of the ambient product that kills these exponents belongs to the polynomial zero locus of \(H\). Expand a polynomial in its monomial basis and group the terms whose monomials restrict to the same character of \(H\). If the polynomial vanishes on \(H\), Dedekind's linear independence of characters forces the sum of coefficients in each group to be zero. At a point killing the relations, the monomials within each group still agree because their exponent differences belong to `diagonalRelations H`. Each group of terms therefore vanishes at that point.

The theorem `mem_iff_diagonalRelations` gives the resulting membership criterion when \(H\) is cut out by polynomials in the ambient product of unit groups.
