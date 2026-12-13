# Matrix centralizers in scalar coordinates

Suppose a $K$-linear coordinate change $e$ identifies the action of a matrix
$T$ on $K^r$ with scalar multiplication by $x_i$ on each factor of
$\prod_i L_i^{d_i}$, where $x$ generates the product of the fields $L_i$ as a
$K$-algebra. `ScalarCoordinateCentralizer` gives an algebra isomorphism $g$
from the matrix centralizer of $T$ onto $\prod_i M_{d_i}(L_i)$, with
$$e(Bv)_i=g(B)_i e(v)_i.$$
This action formula retains the ambient coordinates in the centralizer
restriction of Kazhdan–Patterson, *Towards a generalized Shimura correspondence*
(1986), Theorem 5.2, p. 212.

## Proof

The product of matrix algebras acts componentwise. Conjugating this action
back by $e$ gives matrices commuting with $T$ by linearity over each $L_i$.
Testing on vectors supported in one factor proves injectivity.

For surjectivity, a matrix commuting with $T$ becomes an endomorphism
commuting with multiplication by $x$. Polynomial induction gives commutation
with all tuples of scalars. Applying it to a tuple supported in one coordinate
shows that each output depends only on the corresponding input and is linear
over the corresponding field. The matrices of these linear maps give the
preimage. Inverting the resulting algebra equivalence gives $g$ and the
claimed formula.
