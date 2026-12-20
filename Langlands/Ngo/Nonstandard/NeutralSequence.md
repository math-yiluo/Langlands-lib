# Splitting a global neutral point count

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.8.2 and §4.9.3, relates the affine part of the Picard group to local groups and describes the quotient by the connected affine part. `NeutralSequence` isolates a scheme calculation useful in Corollary 8.4.4 and §8.8.7 when the affine contribution is concentrated at a distinguished place. It assumes the sequence and a finite surjection from the local group. Constructing such data from a Hitchin fibre is a separate geometric problem.

Let $E/k$ be an extension of finite fields. For commutative group schemes locally of finite type, take $G$ over $k$ and $P,A$ over $E$. Suppose there is a surjection $q:P^0\to A^0$ and a finite surjection $f:(G^0)_E\to \ker q$. The result `NeutralSequence.order_eq` is
$$
  \#P^0(E)=\#A^0(E)\,\#G^0(E).
$$

First, `kernel_order` uses geometric connectedness of $G^0$ and surjectivity of $f$ to prove connectedness of the kernel. The scalar extension of $G^0$ is commutative and of finite type, so `card_rationalPoints_of_commutative` gives equality of the point orders under $f$. `baseChangeCoeffEquiv` expresses the source order using $E$ as a coefficient field over $k$.

The inclusion of $P^0$ into $P$ gives commutativity of $P^0$, hence of the kernel. The kernel is of finite type by the closed immersion into $P^0$ and the pullback description of the kernel. Applying `card_rationalPoints_of_exact` to $q$ and converting rational points to coefficient points proves the formula.
