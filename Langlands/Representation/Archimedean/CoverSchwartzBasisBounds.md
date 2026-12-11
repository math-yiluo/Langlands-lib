# Bounds for translated Schwartz derivatives in a finite Lie basis

A mixed orbit derivative expands in a finite Lie basis in any position
of its word. To extend the expansion to positions beyond the first, the
proof differentiates the finite sum along each preceding direction. The
corresponding identity for the weighted \(L^1\) coordinate follows from
the almost-everywhere representatives of those coordinates.

The translation estimates use a finite central cover, a fixed finite
real basis of the Lie algebra, and a left-invariant measure on the
cover with its Borel structure and measurable multiplication. Left
invariance justifies the change of variables in the weighted \(L^1\)
estimate.

The estimate `norm_adjoint_cover_le` bounds the inverse adjoint of a Lie vector
by the norm of the vector times the square of the algebraic scale. The proof uses
the two factors in conjugation and then bounds each basis coordinate by
the operator norm of its coordinate functional. Iterating the expansion
and applying the triangle inequality gives finite bounds using only
basis words of the same length. The pointwise estimate costs two powers
of the scale per letter. The weighted estimate also includes the weight
exponent from left translation.

These estimates are derived for a finite-cover analogue of Lemma 12.7
of Bernstein and Krötz, *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, §12.1.5, which sums translated tests with rapidly decreasing
coefficients. Theorem 12.8 constructs the corrections to the remainder.
