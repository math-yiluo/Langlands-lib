# Prescribed-slope trace of a product induction on an order slice

Let \(B\) be the inducing Levi shape and \(C\) the parahoric test shape
in \(\mathrm{GL}_{m+1}(F)\). Give each general linear group its Haar
measure of volume one on the standard maximal compact subgroup.
Assume the determinant character is trivial on the ambient standard
maximal compact subgroup. Write the slope as \(j/e\), with \(e>0\),
and take the scalar \(c\) of order \(-j\) in the prescribed-slope cutoff.

`CyclicInducedSlopeSliceTraceStatement` gives the determinant-twisted
trace of normalized product induction on the prescribed-slope cutoff
of a parahoric order slice. Given nonnegative block orders \(d_i\)
with the test's total order and \(e d_i=j B_i\), the formula sums over
minimal double coset representatives for the two shapes. Each term is
the product of the prescribed-slope traces of the restricted block
tests at orders \(d_i\), multiplied by the Levi half-modulus weight
at those orders.

The proof uses the twisted Van Dijk identity and passes the cutoff
through the constant term to the blockwise slope locus. The weighted
constant term of the underlying test is the ordinary constant term
by the triviality of the character on the compact group. The cutoff
commutes with conjugation, so the Levi trace composed with the cutoff
satisfies the conjugation invariance for the full order-slice
constant-term expansion. The Levi Haar measure is the product of the
volume-one block measures. The cutoff of an external product is the
external product of the block cutoffs, and its tensor trace factors.
Every other tuple has a block whose prescribed-slope locus and
determinant-order slice are disjoint, giving a zero factor.

This is the block trace factorization in Waldspurger's III.5 and VIII.2
applied to the explicit order-slice constant term.
[Waldspurger, 1991, pp. 864 and 892–893](https://doi.org/10.4153/CJM-1991-049-5)
