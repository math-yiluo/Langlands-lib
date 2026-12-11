# Comparison of real exponent bounds in chamber expansions

`ChamberExpansionExponentComparisonStatement` transfers a real linear bound on
the active exponents of one normalized chamber expansion to the leading
exponents of another expansion of the same function. The second expansion has
finitely many leading exponents, and each of its active exponents is a leading
exponent minus a sum of positive restricted roots. The original bound is
assumed on the open chamber, and the resulting bound holds on its closure.

The open chamber has a dense set of directions that separate the leading
exponents, since every coincidence lies in a proper linear subspace. Fix one of
these directions and take an affine ray based at a point where a maximal
coefficient of the second expansion is nonzero. After shifting the exponential
rates by the maximal real part, the first series tends to zero if that real part
exceeds the proposed bound. In the second series, the positive roots and the
finite leading set give a common negative gap for all rates below the maximum.
`exponentialPolynomialLeadingVanishing` forces the maximal polynomial to
vanish, contradicting its value at the base point. Continuity extends the bound
to the closed chamber.

This comparison allows a strict bound obtained by restricting ambient
exponents to the complementary split component to be used in the
leading-exponent integrability criterion. These are the bounds used in
Langlands, *On the classification of irreducible representations of real
algebraic groups*, §4, pp. 75–76.
