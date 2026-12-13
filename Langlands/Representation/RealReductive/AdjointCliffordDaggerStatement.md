# The positive involution on the adjoint Clifford algebra

Let $R$ be a linear real reductive group in the real algebra $A$ with
positive involution $\dagger$. Form the Clifford algebra $C$ of its real
Lie algebra for $Q(X)=\operatorname{Tr}_A(L_{X^2})$. There exists a
real linear anti-involution $d$ of $C$ fixing the identity with
$$d(\iota X)=\iota(X^\dagger),\qquad
\operatorname{Tr}_C(L_{d(x)x})>0\quad(x\ne0).$$
Here $L$ denotes left multiplication, on the full algebra indicated by
the subscript. `daggerLie` is the restriction of the given involution,
with no extra minus sign. Positivity is algebraic and does not require
a topology on $C$.

This internal statement supplies the Clifford factor of a linear realization
of a cover lifting the adjoint action. The motivation for the covering
step is Knapp (1986), Theorem 9.20, printed pp. 310–311. The Clifford
construction is separate from the simply connected complexification used
there. The formula is motivated by composing reversion with the automorphism
induced by $X\mapsto X^\dagger$, which preserves $Q$. For an orthogonal
basis adapted to the two eigenspaces of this map, the products of distinct
basis vectors in increasing order give the Clifford basis of
`Langlands.LinearAlgebra.CliffordEvenCentralizer`. This suggests testing
positivity of the regular trace pairing on those products.
