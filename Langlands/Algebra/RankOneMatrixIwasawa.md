# The rank-one matrix Iwasawa decomposition in a Witt basis

The positive and negative isotropic directions in the Witt basis are
interchanged by the signature involution. Simultaneously swapping their rows
and columns implements conjugation by that involution. The fixed matrices
form the Lie subalgebra `compact` for the complexified compact part.

`exists_positive_smul_splitElement_add_compact` expresses every matrix as a
sum from the positive Lie subalgebra, the line spanned by the split element,
and `compact`. To obtain the compact summand, retain the entries of negative
degree, fill in their partners of positive degree by the swap, and average
the entries of degree zero with their swapped partners. Subtracting this
compact summand leaves opposite entries on the two distinguished diagonal
coordinates and a positive matrix. The opposite diagonal entries are
removed by subtracting a scalar multiple of the split element.

The bracket formula also identifies the centralizer of the split element as
the matrices supported on entries of degree zero. The integral eigenspaces
span the matrix algebra because each matrix unit is an eigenvector.

The construction realizes the complexified Iwasawa sum from Stafford and
Wallach, *The Restriction of Admissible Modules to Parabolic Subalgebras*,
§1, p. 334, in the matrix model with one positive and one negative isotropic
direction. [Stafford and Wallach (1982)](https://doi.org/10.2307/1998963)
