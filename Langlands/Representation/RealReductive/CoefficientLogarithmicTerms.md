# Logarithmic terms in the fixed split basis

A solution in central and root logarithmic coordinates has central monomials
and root binomial polynomials as its polynomial factors. This module writes
those factors in the fixed real basis of the split component and applies a
complex linear functional to their vector coefficients.

Each coordinate linear form is a polynomial of degree at most one. The
binomial of order `n` is the product of `n` affine factors divided by `n!`, so
it has degree at most `n`. The central monomial degrees and the root binomial
orders therefore give a uniform bound on the total degree.

`polynomialTerm_logarithmicTermPolynomial` gives the original scalar term
with its normalized weight. The sum of the coordinate weights pulls back
along the real coordinate map. Adding the half-sum of positive roots offsets
the normalization in `CoefficientExpansion.polynomialTerm`.
