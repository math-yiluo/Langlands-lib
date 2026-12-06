# Finite block expansions of derivatives

The condition on each translated restriction of an induced function expresses
its pullback as a finite linear combination of products of functions from the
block spaces. `exists_blockRestrictionExpansion` writes the coefficients as a
finitely supported function on tuples of block functions.

`exists_inducedDerivativeExpansion` fixes such an expansion for each of the
finitely many right representatives. It chooses the block evaluation points
using the surjectivity of the ordered block product. The height of each block is
at most the height of the block diagonal matrix, which is bounded by a fixed
multiple of the height of the input point.

The proof uses the archimedean germ comparison for the selected representative
and evaluates the ordered product of operators on that germ. Slice independence
identifies each term with the corresponding derivative on a block cover. The
same representatives, coefficients, and evaluation points work for every
ordered block operator. This independence permits a common growth exponent and
a single finite-dimensional space for the centre derivatives.
