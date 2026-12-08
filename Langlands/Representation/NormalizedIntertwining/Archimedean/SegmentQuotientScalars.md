# Scalar normalization for archimedean segment quotients

Mœglin and Waldspurger compare the normalized operator on segment quotients
with the restriction of the normalized operator on the repeated discrete
series blocks in §I.10, printed p. 639, of *Le spectre résiduel de GL(n)*
(1989). The calculation here uses the pair factors in the normalization of
§I.2, printed p. 609.

The proof uses the equivalence between a fine inversion and a coarse
inversion equipped with two positions, one in each segment. For a fixed
coarse inversion, the product over these two positions is the reciprocal
pair \(L\)-factor for the two lists of twisted parameters. Twisting the
first parameter by \(a\) and the second by \(b\) shifts the reciprocal
factor's argument by \(a-b\). The calculation applies at both arguments of
the normalizing factor.

The quotient of the fine epsilon product by the coarse epsilon product is an
entire nowhere-zero function on the coarse parameter space. Multiplying the
coarse normalizing denominator by this function gives the fine denominator
on the segment slice, including at the zeros of the reciprocal \(L\)-factors.

The segment quotient parameter lists come from induction in stages and the
quotient maps. The fine blocks are repeated copies of the original discrete
series blocks, each with a singleton parameter list. In the complex case
`complexSegmentQuotientScalarComparison` uses complex Langlands parameter
uniqueness. In the real case `realSegmentQuotientScalarComparison` uses
tempered parameter uniqueness on the fine blocks and assumes
`RealLanglandsQuotientUniqueStatement` for the coarse blocks.
