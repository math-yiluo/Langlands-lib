# The pinned involution in symmetric Levi coordinates

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §1.4 and Appendix C.2, p. 169, use the pinned involution and the symmetric standard Levi in their definition of the twisted derivative. This module computes the action on that Levi. It works over a field $E$ with an involutive $F$-algebra automorphism $\sigma$, including the identity.

Write $\theta_k$ for `glTwist σ k hσ`. On the coordinates of `SymmetricBlocks.coordinates`, `productTwist` sends $((a,b),c)$ to
$$
((\theta_d(b),\theta_d(a)),\theta_m(c)).
$$
The outer action is `TwistedExtension.exchange`, since the inverse of the pinned automorphism has the same formula. This product action squares to the identity and is continuous if $E$ is a topological ring and $\sigma$ is continuous.

`in_coordinates` proves the formula whenever the ambient twist takes the block embedding of $x$ to that of $y$. In zero-based indices `twist_entry` computes entry $(i,j)$ as $(-1)^{i+j}\sigma((g^{-1})_{n-1-j,n-1-i})$. For a size-$k$ block at offset $a$, reversal selects the block at offset $n-a-k$ and reverses its internal indices. The two signs from the offset multiply to $(-1)^{2a}=1$. Applying this calculation at each diagonal block gives the asserted action. If $m=0$, only two blocks occur and the middle coordinate is the identity of $\mathrm{GL}_0$.
