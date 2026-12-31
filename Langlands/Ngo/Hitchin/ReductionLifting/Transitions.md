# Correcting transitions

Let $a:U\to W$ be flat and surjective with $U,W$ affine, over a common scheme $S$. Write `Pair a` and `Triple a` for the double and triple fibre products over $W$. With left actions the transition $x(u,v)$ sends the frame at $v$ to that at $u$, so the cocycle identity is $x(u,v)x(v,w)=x(u,w)$.

For smooth groups $J,K$ over $S$ and a homomorphism $i:J\to K$, `Cover.correct` starts with a preliminary map $e$ from the double product to $J$ whose reduction and image in $K$ satisfy the cocycle identity. It produces a cocycle with the same image and reduction. The equation on the triple product compares the pair
$$
(x(u,v)x(v,w),i(x(u,v)))
$$
with $(x(u,w),i(e(u,v)))$. This is an equation with three evaluations of the unknown map. Its target is smooth because it is the product of two smooth schemes.

After adjoining an index $c$ in the cover, use $e(u,c)e(v,c)^{-1}$. Cancellation gives the cocycle identity, the cocycle condition on the image gives the prescribed image, and the reduced cocycle condition gives the prescribed reduction. `Operation.solve` therefore applies. Testing the first projection at arbitrary triples gives the cocycle identity. For the image equality one tests the second projection at triples with last index equal to the first. This is a direct calculation for the affine lifting argument.
