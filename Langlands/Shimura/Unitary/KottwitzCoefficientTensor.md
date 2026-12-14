# Quadratic coefficients after a scalar extension

This module gives the algebra identities for the scalar and unitary factors in the product comparison of Clozel, §6.1, pp. 282–285. They follow from tensor product algebra.

For fields $k\subset F$, an $F$-algebra $M$ and a commutative $k$-algebra $L$, `scalar` extends the inclusion of $F$ into $M$ by $L$. When $M$ is nonzero this map is injective by flatness over $k$. Swapping the tensor factors and cancelling base change gives `tensor`, the ring isomorphism
\[
 (F\otimes_k L)\otimes_F M\simeq M\otimes_k L.
\]
`tensor_tmul` computes it as multiplication of the two structure maps.

`involution` acts on the $M$ factor. For a cyclic quadratic algebra in characteristic zero, `fixed_iff` identifies its fixed elements with the image of `scalar`. Indeed, on a pure tensor the sum with its conjugate has first factor in $F$. Additivity extends this fact to every tensor, and division by two recovers each fixed tensor from its sum. Conversely the involution fixes the scalar image on pure tensors, hence everywhere.
