# Matrix coordinates and the diagonal centralizer

This module gives the algebraic calculations behind [split kernel evaluation](SplitMatrixEvaluation.md).
Write $G=\mathrm{GL}_2$. The map `coord` is the linear equivalence from matrices to
the rational Lie algebra obtained with dual numbers. The isomorphism `mat` evaluates
a rational point as an invertible matrix. The general linear adjoint formula gives
`smul_coord`, so the action in these coordinates is $X\mapsto gXg^{-1}$.

`tracePairing` transports $B(X,Y)=\operatorname{tr}(XY)$ across `coord`. Cyclicity
of trace gives symmetry and conjugation invariance. Pairing with the matrix unit
$E_{ji}$ reads off the $(i,j)$ entry, proving nondegeneracy.

For $D=\operatorname{diag}(a,b)$ with $a\ne b$, `blockEquiv` separates diagonal
from off-diagonal coordinates. In these coordinates $\operatorname{ad}D$ vanishes
on the first pair and acts on the second pair by multiplication by $a-b$ and
$b-a$, respectively. The second block is injective, so the determinant modulo
the kernel is $(a-b)(b-a)$. Taking the positive square root of the residue-normalized
absolute value gives $|a-b|_F$ in `lieDiscriminantFactor_diag`.

The regularity proof also identifies the centralizer **as a subgroup functor**.
Over any commutative $F$-algebra, the dual-number commutation test for a constant
matrix reduces to ordinary commutation with $D$. Since the image of $a-b$ is a
unit, this says exactly that both off-diagonal entries vanish. The invertible
matrices satisfying this condition are the image of the diagonal torus.
`isRepresentedBy_diagonalTorus` gives the two inclusions of subgroup functors,
and `regular_diag` applies maximality of this torus and the discriminant calculation.

In characteristic zero, conjugating $\operatorname{diag}(1,-1)$ by a rational
normalizer element gives a diagonal matrix. Comparing entries in $SB=B\operatorname{diag}(1,-1)$,
where $B$ is the normalizer element and $S$ is the conjugate, forces $B$ to be
diagonal or antidiagonal. The permutation matrix interchanges the two cases.
`weylOrder_diag` uses the index-two criterion for the diagonal subgroup in its normalizer.
