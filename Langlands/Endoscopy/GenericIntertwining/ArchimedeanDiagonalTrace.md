# The trace pairing on the classical diagonal lattice

Let \(m=\kappa.\mathrm{dim}(n)\), let \(K\) be the matrix entry field
and let \(d=\dim_{\mathbb R}K\). For integral lattice vectors \(x,y\),
`trace_splitMatrix` computes the real regular trace pairing as

\[
 B(H_x,H_y)=m d\,a_\kappa (x\cdot y),\qquad
 a_{\mathrm{linear}}=1,\quad
 a_{\mathrm{odd}}=a_{\mathrm{symplectic}}=a_{\mathrm{even}}=2.
\]

Here \(H_x\) denotes `splitMatrix κ K x`. The proof uses the entrywise
real basis of the matrix algebra and `Langlands.Shimura.matrix_repr_apply`.
Each real diagonal entry of \(H_xH_y\) scales the corresponding row,
contributing \(m d\) copies of that entry to the trace of left
multiplication. `exponent_dot` sums the products of exponents.
For the linear kind these are the ordinary coordinate products. In the
other three kinds, summing over the left coordinates and their reversals
counts the products twice. Every unused middle coordinate contributes
zero.

For a nonzero real \(e\), `diagonalScale` divides the trace coefficient
by \(e\), with value one when the coefficient vanishes. In that case
the lattice is zero. `SplitMatrices.traceTwist_eval` then evaluates
the normalized trace twist of \(H_x\) on \(H_y\) as \(e(x\cdot y)\)
in \(\mathbb C\) for split central cocharacters. This separates the
choice of exponent \(e\) in the normalized absolute value on positive
reals from the dimension of the matrix entry field. For example, the
real unitary model uses \(e=1\) with complex matrices.
