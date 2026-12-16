# Computing the kernel order by reduction of the integral cokernel

`kernelOrder` proves `KernelOrderStatement`. First consider a map $g:T\to U$
of finite commutative group schemes of $p$-power exponent over the perfect
field. The image of $g^*$ is stable under both Dieudonné operators, so they
descend to the quotient of $D(T)$ by this image. The quotient has finite
length. Essential surjectivity and the bijection on morphisms realize the
quotient projection as pullback by a map $j:Z\to T$ with $gj=0$.

Let $i:K\to T$ be the actual kernel inclusion. The map $j$ factors through
$i$, giving $\ker i^*\subseteq\operatorname{im}g^*$. The zero composite
gives the reverse inclusion. Applying the same projection construction to
$i$ gives a map into $K$ killed by $i$, hence zero. This proves surjectivity
of $i^*$. The rank formula `order_eq` on $K$ gives its order from the length
of $D(K)$. The comparison `sectionsCoordinateEquiv` and the affine spectrum
of the Hopf algebra identify this rank with the native rank of the structure
morphism.

For the tower map $f$, compose evaluation at level $n$ with pullback to the
kernel there. Both are surjective. An element in the kernel of this composite
has level value in the image of $f_n^*$. Lift a preimage to the inverse limit
and subtract its pullback. The difference is divisible by $p^n$, so by the
hypothesis it too belongs to the image of $f^*$. Conversely, every pullback
maps to zero. The first isomorphism theorem now identifies the quotient in
the stated formula with the module of the finite kernel.
