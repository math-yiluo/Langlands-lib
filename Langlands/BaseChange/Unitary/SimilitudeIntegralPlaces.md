# Integral lattices over all places above a finite place

For number fields $L/k$ and an $L$-algebra $B$, fix any finite bases $c$ of $B/k$ and $b$ of $B/L$. Outside a finite set of places $v$ of $k$, the isomorphism
\[
 k_v\otimes_k B\longrightarrow\prod_{w\mid v} L_w\otimes_L B
\]
from `PlaceTensor.placeTensorEquiv` identifies the $c$-lattice with the product of the $b$-lattices. The result `eventually_places_iff` imposes no ramification hypothesis.

This is a relative version of the argument of `KottwitzUnramified.integralCoordinates_iff_places` in `KottwitzCompletedLattices`. The proof first treats a basis $a$ of $L/k$. All basis elements are integral at all places over almost every $v$, which proves the forward implication by expansion. Conversely the coordinates of **every** element of the ring of integers of $L$ are integral at almost every $v$, with a uniform exceptional set obtained by taking a finite $\mathbb Z$-basis. By `integralLocalTensorComparison`, each tuple of local integers comes from a tensor of the two integer rings over the integers of $k$. Transporting this tensor to $k_v\otimes_k L$ and using induction on sums of pure tensors gives the converse.

The extended $i$-th coordinate map of $b$ takes values in $k_v\otimes_k L$. Its $a$-coordinates are the tower basis coordinates, and its values at $w$ are the respective completed $b$-coordinates. Applying the scalar result to each such map proves the assertion for the tower basis. Finally `IntegralBasis.eventually_integralCoordinates_iff` gives the change to $c$.
