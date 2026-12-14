# Counting positive directions by opposite weights

Let the argument list consist of conjugate pairs $X_i,Y_i$ with weights $\alpha_i,-\alpha_i$ for a relative subalgebra. For an integer-valued weight function $d$, `pairedSum` successively applies the operator

$$
d(\chi+\alpha_i)+d(\chi-\alpha_i)+2d(\chi).
$$

For a function $n$, `pairedDifference` instead applies $n(\chi+\alpha_i)-n(\chi-\alpha_i)$. These are the unsigned count of all choices and the signed count with one choice per pair.

Suppose coefficient weight spaces are finite dimensional with dimensions $d$, and the positive dimension bounds for the coefficient diagonal and its negative are respectively $n$ and $-n$. The key estimate works with a linear family of cochains of Lie derivative weight $\chi$ on a finite parameter space. For sign $a=\pm1$ it finds a subspace of parameters where the diagonal with reversal times $a$ is nonnegative, with equality forcing vanishing on all sublists. Twice the codimension is bounded by the unsigned count for $d$ minus $a$ times the signed count for $n$, evaluated at $\chi$.

For the empty list this follows by pulling a positive subspace back along degree-zero evaluation. For a conjugate pair, apply the four-term reversal identity. Contractions shift the weight by the corresponding root, and the double contraction preserves it. Intersect the subspaces for the four resulting families. Codimensions are subadditive under intersection. The two terms preserving the weight carry opposite signs and cancel in the signed count. If the diagonal vanishes, all four terms vanish, and adding and subtracting the two mixed arguments recovers vanishing on all sublists.

`positiveBound_reversed` applies this estimate to an injectively parametrized horizontal family of weight zero whose dimension equals the unsigned count. If the argument list spans modulo the subalgebra, the diagonal is strictly positive on nonzero vectors of the constructed subspace. This gives the signed count as a lower bound for twice the positive dimension minus the total dimension.
