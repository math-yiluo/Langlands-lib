# Computing the inverse by a finite dual system

`virtualProjectiveEnd` proves `VirtualProjectiveEndStatement`. Split a surjection from $B^n$ to $V$. Project the standard basis to vectors $v_j$ in $V$ and use the coordinates of the section as functionals $l_j$, so $\sum_j l_j(x)v_j=x$.

For $r_j(y)$ the endomorphism $x\mapsto l_j(x)y$, send a $W$-linear endomorphism $T$ to the sum of the scalar extensions of $r_j$ evaluated at $T(1\otimes v_j)$. On a pure tensor $a\otimes f$ the first composite reconstructs $f$ using the dual system. For the other composite, the extended rank-one operator associated to a tensor $y$ sends $c\otimes x$ to $c\, l_j(x)y$. Summing this identity gives $T(c\otimes x)$ by linearity. Tensor induction extends both computations to arbitrary tensors.
