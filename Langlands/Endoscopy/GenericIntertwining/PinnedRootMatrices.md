# Pinned action on the absolute root lines

In the determinant computation of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix A.6,
proof of Lemma A.6.1, pp. 154–156, a fixed line for the long root in an
odd unitary triple carries the quadratic character. `PinnedRootMatricesStatement`
derives the signs needed by `ClassicalPinned.RootBasis` from explicit matrix
models. The coordinate calculation uses the following conventions.

Take a standard Levi datum $L$, a weight $\beta$, a topological group with a
continuous complex character $\eta$ of square one, and a finite-dimensional
complex representation $V$. The index set `lines L β` consists of all positive
absolute coroots restricting to $\beta$. In each case assume that $V$ has a basis
indexed by this set. In the two matrix models assume an injective linear map
from $V$ to the indicated matrices, taking the basis to the indicated root
vectors. The kernel of $\eta$ acts trivially on the matrices in the image.

* In the split case the diagram action and the action on $V$ are trivial.
* In the unitary case the diagram acts by negative reversal on $n$ coordinates.
  Write $i^*=n-1-i$ with indices starting at zero. The vector for $e_i-e_j$,
  $i<j$, maps to $E_{ij}$. Outside the kernel the matrix action is
  $X_{rs}\mapsto -(-1)^{r+s}X_{s^*r^*}$ in output entry $(r,s)$, the
  differential of alternating antidiagonal conjugation after inverse transpose.
* In even orthogonal type the diagram negates the last coordinate. Label the
  two isotropic copies by $0,1$. The vector for $e_i-e_j$ ($b=0$) or
  $e_i+e_j$ ($b=1$), $i<j$, maps to
  $E_{(0,i),(b,j)}-E_{(1-b,j),(1,i)}$. Outside the kernel exchange the two
  copies of the last coordinate in both rows and columns.

The conclusion gives a basis permuted by the diagram with reciprocal
coefficients on paired lines. On fixed lines the coefficient is $-1$ in the
odd unitary case and $1$ otherwise. The existence of each matrix realization
for a specified weight space is a separate hypothesis.
