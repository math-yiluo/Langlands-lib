# Diagonal representatives by powers of a common uniformizer

The regular parameters used in Labesse (1990), Proposition 9, pp. 526–528 require actual uniformizer powers. The torus coordinates used to expand traces only fix their orders. This module constructs the required representatives.

`IsCommonUniformizer` requires order one in each coefficient field. A ground-field uniformizer has this property in the upper group by preservation of the scalar valuation. At a base index, lift the index to an upper one. Strict order inequalities on nonzero elements are preserved by both field embeddings. An intermediate integer order strictly between zero and the order of the scalar uniformizer would give an integer strictly between zero and one upstairs. Thus its base order is one as well.

`IsPowerDiagonal` requires that the entries are powers of the scalar unit. To construct `powerDiagonal`, replace each diagonal entry by the power given by its order. Products of opposite conjugate entries are independent of the position by the diagonal order relation for the multiplier. Reversing the pair shows the product is fixed by conjugation. It and its inverse descend to a scalar unit, so the resulting diagonal is a similitude.

For a common uniformizer this operation preserves all diagonal orders. The quotient therefore belongs to the compact torus level. Uniqueness among power diagonals follows by reading each exponent from the order and using injectivity of the matrix realization in positive rank.
