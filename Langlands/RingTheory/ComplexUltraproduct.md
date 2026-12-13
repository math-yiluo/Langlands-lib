# The complex numbers as an ultraproduct

`exists_complex_ultra` gives a surjective ring homomorphism to $\mathbb C$
from a product of algebraically closed fields $F_i$ of cardinality continuum,
indexed by the natural numbers, of characteristics $p_i>i$. Its kernel is
`ultraZeroIdeal`, the sequences vanishing on a set belonging to the chosen
ultrafilter refining the filter at infinity. This description permits direct
transport of polynomial equalities in finitely many entries.

The proof uses coordinatewise inversion to show that this ideal is maximal.
In the quotient each nonzero natural number stays nonzero since the
characteristics eventually exceed it. To find a root of a monic irreducible
polynomial, lift its coefficients to the product. The coefficient at the
original degree is nonzero almost everywhere for the ultrafilter. On that set
the coordinate polynomials have positive degree, so one can choose roots
there and take the class of this sequence, extending it arbitrarily elsewhere.

Bijections $F_i\simeq\mathbb C$ embed the set of complex numbers in the
quotient by taking the corresponding sequences. The product itself has
cardinality at most continuum, giving equality. Thus the classification
of uncountable algebraically closed fields applies via Mathlib's
`IsAlgClosed.ringEquiv_of_equiv_of_charZero`.

For prime $p$, `LargePrimeField p` supplies a possible factor by taking the
algebraic closure of a rational function field in continuum many variables
over $\mathbb Z/p\mathbb Z$. The cardinality follows from the cardinalities
of the polynomial ring and fraction field and the bound on algebraic extensions.
