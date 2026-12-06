# The split spectrum of the positive rank-one coinvariants

The positive coinvariant quotient kills the images of the positive Lie
operators. Any matrix normalizing the positive Lie algebra preserves their
span. In particular the split element \(H=E_{00}-E_{m-1,m-1}\) defines the
quotient operator `positiveCoinvariantSplit`.

Suppose the quotient is finite-dimensional and \(\delta\) is an eigenvalue
of this operator. Nonsurjectivity of \(H-\delta\) on the quotient produces
a nonzero eigenfunctional by annihilating the range. Pullback embeds that
eigenspace in the algebraic dual of the original module. Its functionals
annihilate the images of all positive Lie operators.

Reverse the matrix indices on the dual. For each lower triangular matrix
unit in the new coordinates, the corresponding original unit either has
positive degree for \(H\) and kills the eigenspace, or has degree zero and
preserves it. The finite-dimensional eigenspace therefore contains a
nonzero lower weight vector. In the reversed contragredient coordinates
its weight satisfies \(\lambda_0-\lambda_{m-1}=\delta\).

The principal transpose preserves centrality, as does reversing the
matrix coordinates. Thus an original scalar central action shared with a
nonzero finite-dimensional module gives the same comparison on the dual
modules in the reversed coordinates. The shifted real parts from
`LowerVermaRegularWeight` are distinct. Consequently
\(\operatorname{Re}\delta \ne m-1\).
