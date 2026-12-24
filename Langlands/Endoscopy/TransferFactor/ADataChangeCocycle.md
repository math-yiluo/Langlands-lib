# The product over changes of sign

This is the cocycle calculation of Langlands and Shelstad, *On the definition
of transfer factors* (1987), §2.2, as used in Lemma 3.2.C. Let $g$ be a
gauge on $R$, and let $b_x$ be values in a commutative group with Galois
action. `Gauge.delta` forms
$$
  z(\sigma)=\prod_{x>0,\ \sigma^{-1}x<0} b_x.
$$
The signs are those of $g$. An open kernel of the root action implies
local constancy since every factor depends only on the action on roots.

To reindex the positive product after applying $\sigma$, `move` sends a
positive root to the positive member of the transformed pair. Applying the
same rule with $\sigma^{-1}$ inverts this bijection. For equivariant values
satisfying $b_{-x}=b_x^{-1}$, compare the two signs successively at
$\sigma^{-1}x$ and $\tau^{-1}\sigma^{-1}x$. Two changes cancel by inversion.
This proves $z(\sigma\tau)=z(\sigma)\,\sigma z(\tau)$.

If $b_x=d_x/d_{-x}$ for an equivariant family $d$, the same reindexing gives
$z(\sigma)=t/\sigma(t)$ with $t=\prod_{x>0}d_x$. This explicit coboundary
will remove asymmetric orbits and the norm case of a symmetric orbit.
