# Finite-dimensional Hilbert space kernels

Let \(X\) be compact with a finite Borel measure \(\mu\), and let \(E\) be a
finite-dimensional complex Hilbert space. For a continuous kernel
\(B\colon X\times X\to\mathcal L(E)\), `finiteDimensionalKernelOperator` acts on
\(L^2(X,\mu;E)\). Its value on \(v\) has almost-everywhere representative
\[
  x\longmapsto \int_X B(x,y)v(y)\,d\mu(y).
\]
Each row integral exists. The operator is Hilbert–Schmidt. If \(X\) is second
countable and the operator is trace class, then the diagonal trace is integrable
and the operator trace equals
\[
  \int_X \operatorname{tr}_E B(x,x)\,d\mu(x).
\]

In Lean the operator is a finite sum of scalar kernel operators composed
with coefficient maps and inclusions for the standard orthonormal basis of
\(E\). `isHilbertSchmidt_continuousKernelProfile` and the Hilbert–Schmidt
ideal laws give the Hilbert–Schmidt assertion. The integral action follows
by interchanging the finite sum with the Bochner integral and expanding
both the input and output in the chosen basis.

For the trace, compress the operator to each individual basis component of
the coefficient space. This compression is the scalar operator for the
corresponding diagonal matrix entry of \(B\). The basis expansion on \(L^2\)
and `operatorTraceCyclicity` express the full trace as the sum of the scalar
traces. `traceClassContinuousKernelDiagonal` evaluates each trace, and the
diagonal sum on \(E\) gives the displayed integral. This is the finite-matrix
extension of the scalar diagonal theorem in `TraceClassKernelDiagonalProof`,
whose statement comes from Brislawn's continuous-diagonal criterion.
