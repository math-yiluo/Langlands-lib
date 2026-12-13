# The affine Iwahori cells

`affineIwahori_conj_component` gives the componentwise Iwahori condition for
conjugation by the scaled endpoint swap. Off the chosen orbit the entry bounds
are unchanged. On the orbit, the lower endpoint entry must have order at least
two. The upper endpoint has a weaker bound after the swap, so the ordinary
Iwahori bound suffices there. The unit determinant criterion gives integrality
of the inverse of the conjugate.

`affineIwahori_twoCell_of_lowerRoot` conjugates an endpoint root of order at
least one by the scaled swap. If the resulting upper root is integral, it
belongs to the Iwahori subgroup. Otherwise the upper parameter has order
minus one. The two-by-two cell identity gives lower root factors of order
one and a diagonal factor with unit entries. The block embedding carries
them into the Iwahori subgroup.

For the left root factor, the lower-first Borel factorization isolates the
opposite unipotent term. Subtracting a lower root entry of order at least one
changes its endpoint entry by that parameter. In a paired factor the
parameter is the endpoint entry itself. In a fixed factor the integral
trace correction supplies a skew parameter congruent to that entry modulo
the square of the maximal ideal. In each case the remaining factors
conjugate into the Iwahori. Conjugation of the root piece by an arbitrary
monomial element requires an order bound on a single entry at the selected
index. The two opposite entry orders sum to one, and composing with the
affine reflection interchanges them and adds two to the new lower bound.
This gives the disjunction in `HasIwahoriCompressionFactorization`.
