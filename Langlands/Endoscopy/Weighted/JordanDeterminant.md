# Determinants for a commuting finite and topologically unipotent pair

`detModuloKernel A` is the determinant of the map induced by `A` on the
quotient by its kernel. For a nonsemisimple zero eigenvalue it can vanish.

`JordanDeterminantStatement` works over a complete nontrivially normed
ultrametric field `F` of characteristic zero with `‖p‖ < 1` for a prime `p`.
Let `T` and `U` commute on a finite dimensional space `V`. Suppose a positive
power of `T` prime to `p` is the identity and `U` raised to the successive
powers of `p` tends to the identity. Let `i` identify a second finite dimensional
space `W` with the fixed space of `T`. Write `B` for the action of `U` there,
so `U (i x) = i (B x)`. Suppose the exponential series of the endomorphism
`A` of `W` converges to `B`. Both limits are tested on vectors by all linear
functionals into normed field extensions in the universe of `F`. These tests
follow from entrywise convergence, since in finite coordinates the functionals
are finite sums of continuous scalar multiples.

The kernel of `1 - U * T` is the image under `i` of the kernel of `A`, and

\[
  |\det((1-UT)_{V/\ker(1-UT)})|=|\det(A_{W/\ker A})|.
\]

This is a linear formulation derived from J.-L. Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §4.4, pp. 144–146, especially the eigenvalue
calculation on p. 145 between (2) and (3), and (4) on p. 146
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
In that calculation `T` and `U` are the actions of the finite part and the
exponential part on the ambient Lie algebra, and `A` is the Lie adjoint
operator on the Lie algebra of the connected centralizer of the finite part.
On the quotient by the fixed space, nonidentity prime-to-`p` roots of unity
remain distinct from one on reduction. On the fixed space, the divided
exponential has unit eigenvalues. This motivates the version with convergence
hypotheses and without a diagonalizability assumption. This file states the
comparison and does not prove it.

The half exponent printed only on the right of the discriminant comparison
on p. 145 is inconsistent with the equality of valuations in the preceding
sentence and the square roots on both sides of the passage from (2) to (4).
The statement compares the absolute values before taking square roots. This
reading follows the calculation itself. The author's *Errata*, 3 November
2009, §1, p. 1 (`waldspurger-2009-errata-pondere-tordu`, SHA-256
`a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`),
addresses a separate coefficient on pp. 140 and 171–172.
