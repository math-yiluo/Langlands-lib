# Computing transfer in quotient coordinates

Take a surjection $q:W\to G$ with a normalized section $s$. This module
relates the kernel coordinates in [the pushout](ExtensionPushout.md) to the
coset product in [the transfer formula](TransferDoubleCoset.md).
The element `s.factor g x` is
$$
 k_s(g,x)=s(g)x s(gq(x))^{-1}\in\ker q.
$$
`factor_mul` splits the factor for $xy$ at $gq(x)$. `factor_eq` factors
$k_s(g,x)$ into the conjugate of $x s(q(x))^{-1}$ by $s(g)$ and the factor
set of $s$ at $(g,q(x))$.

For finite $G$ and $f:\ker q\to A$ with $A$ abelian, `transfer_factor`
identifies the transfer of $f$ at $x$ with $\prod_g f(k_s(g,x))$.
The proof identifies $W/\ker q$ with $G$ by $q$. For a coset with image
$g^{-1}$, take $s(g)^{-1}$ as its representative. Left translation by
$x^{-1}$ changes the index $g$ to $gq(x)$, as required by the transfer
product.

If $t$ is a second section, set $a_g=t(g)s(g)^{-1}$. Then `factor_change`
gives $k_t(g,x)=a_g k_s(g,x)a_{gq(x)}^{-1}$. Allowing $f_g$ to depend on
$g$, `prod_factor_change` collects the two changes in the product as
$\prod_g f_g(a_g)$ and the inverse of $\prod_g f_{gq(x)^{-1}}(a_g)$.
This follows by reindexing the final factor by right translation.
