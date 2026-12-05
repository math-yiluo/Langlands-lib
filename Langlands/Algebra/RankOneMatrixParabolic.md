# The positive root algebra of a rank-one matrix grading

Let \(a,b\) be distinct indices of a complex matrix algebra. Give the
coordinates \(a,b\) weights \(1,-1\), respectively, and give the other
coordinates weight zero. The resulting diagonal matrix is `splitElement`.
The commutator with this matrix acts on the matrix unit \(E_{ij}\) by the
difference of the weights at \(i\) and \(j\). This gives the defining support
condition for `positive`, the Lie subalgebra of strictly positive weights.

A nonzero summand in the \((i,j)\)-entry of a product of two positive
matrices requires a strictly decreasing chain of three weights. Thus the
only possible nonzero entry is \((a,b)\). The bracket of two elements of
`positive` is therefore a scalar multiple of `centralRoot`, the matrix unit
\(E_{ab}\). That matrix unit has weight two and commutes with the positive
subalgebra, since the \(b\)-row and \(a\)-column of any positive matrix vanish.

These are the matrix computations for the positive part of the rank-one
grading used in Stafford and Wallach, *The Restriction of Admissible Modules
to Parabolic Subalgebras*, Proposition 3.2, pp. 337–338. The choice of the
diagonal element realizes that grading in coordinates adapted to the two
isotropic lines. [Stafford and Wallach (1982)](https://doi.org/10.2307/1998963)
