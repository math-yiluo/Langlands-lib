# Frobenius fibres for the residue count

`residueCount` proves [ResidueCountStatement](ResidueCount.md).
Let $P=Z(K)\times H(K)$ and $Q=G(K)$ with Frobenius maps $\sigma,\tau$.
Write $A=\ker f$ and $W=f^{-1}(Q^\tau)$. Choose a lift $s(x)$ of each
$x\in Q$. Then $(x,a)\mapsto s(x)a$ identifies $Q^\tau\times A$ with $W$.

Apply `FiniteFieldTorsorPoint.exists_eq_inv_mul_frobenius` to the smooth
connected affine groups $Z$ and $H$ separately. For each $a\in A$ this
gives $b(a)\in P$ with $b(a)^{-1}\sigma(b(a))=a$. There is a second
bijection $P^\sigma\times A\to W$ sending $(x,a)$ to $x b(a)$. For
$w\in W$, recover $a=w^{-1}\sigma(w)$, which belongs to the kernel by
equivariance. Then $w b(a)^{-1}$ is fixed by $\sigma$. Comparing the
two cardinalities and cancelling the nonzero finite order of $A$ gives
$\#Q^\tau=\#P^\sigma$.

Finally `card_fixed` identifies rational points with the fixed geometric
points of each affine group by using the coordinates of its affine
presentation. A fixed coordinate has $q$-th power equal to itself, so it
has a unique lift to $k$. Injectivity of $k\to K$ proves that the lifts
define a $k$-algebra homomorphism. Fixed points of the product are pairs
of fixed points, giving the stated count.
