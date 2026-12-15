# Height orbits for the normalized rank-two group

In the notation of `KPArchRadial`, `shear x` is the elementary upper
transvection with entry $x$ at $(0,1)$, defined using `transvectionUnit`.
It preserves height by left multiplication. Right unitary multiplication
also preserves height because it preserves the Gram matrix of the rows
and the determinant norm.

The explicit decomposition `project_decomposition` follows from these
matrix definitions over either real or complex scalars. At height zero
with determinant norm one, the last row has squared length one. Subtract
its orthogonal projection from the first row by a shear. The Gram matrix
then has zero off-diagonal entries and last diagonal entry one. Its
determinant is one, forcing the other entry to be one. This proves
`shear_unitary_of_height_zero`. To treat general height $t$, apply that
lemma to the determinant-normalized product of `shift (-t)` with the
original matrix. Undo the shift, commuting it past the shear by multiplying
the shear parameter by $e^t$. The result is a shear times the normalized
shift at $t$ times a unitary matrix.
