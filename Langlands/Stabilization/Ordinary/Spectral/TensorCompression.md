# Compression by local image spaces

The comparison of ordinary columns in Arthur, *A stable trace formula I*, §6, pp. 88–89, (6.6), involves characters at several places. For the level groups of §3, pp. 38–39, the height constraint can couple those places. This auxiliary Hilbert space calculation permits a single operator on the level group to be compressed using information at the individual places. It does not require the test function to be a pure tensor.

`PureFamily` consists of a continuous multilinear map from a finite family of complex inner product spaces to one such space, multiplying inner products and with total image. For complete spaces, `Supported E x` requires the adjoint of each one-variable slice of that map to send $x$ into the prescribed subspace $E_v$, for every choice of the other variables.

Suppose each $E_v$ is finite dimensional. Let $u_j$ be the pure vectors obtained by choosing one member of an orthonormal basis of each $E_v$. For a supported vector, `expansion` proves

$$x=\sum_j \langle u_j,x\rangle u_j.$$

Indeed in the pairing of $x$ with a pure vector we can orthogonally project any one factor onto $E_v$ by the adjoint condition. Finite induction projects every factor. Multilinear expansion and the inner product identity give the formula against the total family and hence in the Hilbert space.

If every output of a bounded operator $T$ is supported, `trace` proves it is trace class and gives $\sum_j\langle u_j,T u_j\rangle$ for its operator trace. The proof factors $T$ through the Euclidean coordinate space by the expansion and computes the diagonal of the reversed composition. The support condition and the tensor realization are hypotheses here.
