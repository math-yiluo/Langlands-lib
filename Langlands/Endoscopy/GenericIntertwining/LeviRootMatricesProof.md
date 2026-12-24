# Ordering root vectors for triangular conjugation

`leviRootMatrices` takes $m=A(jP^{-1}j^{-1})$. Its action on matrices is
conjugation by $U$. For each $a$, choose a nonzero entry $(i,k)$ of $R(B_a)$
maximizing $i-k$ and call the maximum $d_a$. Such an entry exists by
injectivity. Only $B_a$ contributes at that position in a basis expansion,
since its weight is determined by the position. Thus the entry of $R(y)$
there gives the $a$-coordinate of $y$ times the chosen nonzero entry.

Take $b$ with $d_b\le d_a$ and write $X=R(B_b)$. In entry $(i,k)$ of
$UXU^{-1}$, a contributing term $U_{ir} X_{rl}(U^{-1})_{lk}$ must have
$r\ge i$ and $l\le k$ by triangularity. But
$$
r-l\le d_b\le d_a=i-k,
$$
so $r=i$ and $l=k$. The diagonal of the inverse is the reciprocal diagonal
by the same multiplication rule. Hence conjugation scales this entry by
$\tau(\xi_i)/\tau(\xi_k)=\tau(a)$. Cancelling the nonzero entry of $R(B_a)$
shows that the $a$-coordinate of $m(B_b)$ is $\tau(a)$ times the $a$-coordinate
of $B_b$.

Finally sort a finite enumeration by increasing $d_a$ and reindex the basis.
The coordinate formula gives all the diagonal entries and zeroes below them,
including when distinct indices have equal maxima. This proves the required
`HasWeights` in the factorization of $A$.
