# The conjugate torus commutes with the torus

The commutation step of the split toral centralizer calculation uses
the coordinate tests of `ToralStabilizerCoordinates`. Let $i:T\to G$
be the pinned torus, and let the full root product be invertible at
the coordinates $x$ of a toral tangent $\xi$ over a $k$-algebra $A$.
If $g\in G(A)$ fixes $di(\xi)$, `commute_conj` proves
$$
i(s)\,(g\,i(t)\,g^{-1})=(g\,i(t)\,g^{-1})\,i(s)
\qquad(s,t\in T(A)).
$$

`tangent_map` and `fixed_map` transport the coordinate condition and
the stabilizer condition along algebra homomorphisms. They use
naturality of character evaluation and of the adjoint action on dual
numbers. The representation law shows that $g^{-1}$ also fixes the
vector. The torus fixes it by `toralVector_fixed`, so $g\,i(t)\,g^{-1}$
does as well.

First suppose a stabilizer point $y$ reduces to the identity under
$f:A\to B$ and $\bigcap_n(\ker f)^n=0$. Compare $y$ and
$i(s)y\,i(s)^{-1}$ as algebra maps on $k[G]$. Both carry the
augmentation ideal into $\ker f$. Their values coincide on weight zero
by invariance, and on root weights because the values at $y$ vanish
and conjugation scales them by the character. `difference_mem_pow`
and the intersection condition give equality of the points. This is
`commute_of_reduces`.

For the general case take $D=k[T]$ and the universal point
$u\in T(A\otimes_k D)$ defined by the inclusion of the right factor.
Extend $s,g,\xi,x$ along the left factor. The point
$y=g\,i(u)\,g^{-1}$ reduces to the identity under evaluation at
$1\in T(A)$. By `baseAugmentationIdeal_eq` the kernel of evaluation
is the extended augmentation ideal of $D$. The split torus is smooth,
connected and affine of finite type, so $D$ is a Noetherian domain.
Apply `tensor_separated` and `commute_of_reduces` over $A\otimes_k D$.
Finally evaluation at $t$ fixes the left factor and sends $u$ to $t$,
which gives the formula over $A$.
