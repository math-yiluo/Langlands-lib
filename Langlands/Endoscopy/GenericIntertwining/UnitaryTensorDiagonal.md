# Triangular diagonals with exchange of the tensor factors

Let $A,B$ be invertible complex matrices of size $m$ and $X$ the matrix of an action on square matrices in the coordinates `ClassicalReflection.flatten`. `UnitaryTensorDiagonalStatement` gives two triangular diagonal formulas.

* If the action is $Z\mapsto AZB^t$ and $A,B$ have indexed triangular diagonals $u_i,v_j$, the action has diagonal $u_iv_j$.
* Suppose the action is $Z\mapsto A(\delta Z^t)B^t$ and $AB$ has triangular diagonal $t_i^2$, with nonzero $t_i$ on a linearly ordered set. Then the diagonal at $(i,j)$ is $\delta t_it_j$ for $i\le j$ and $-\delta t_it_j$ for $j<i$.

In particular there is only one value $\delta t_i^2$ per fixed position, and each exchanged pair gives opposite values. These are statements about labelled triangular forms and allow repeated eigenvalues.

This is the matrix computation for tensor induction on the pure unitary blocks in the proof of AGIKMS, Appendix A.6, Lemma A.6.1. The second action models an element of the outside coset, where the product $AB$ comes from the square of the element and the scalar $\delta$ records the Asai sign.
