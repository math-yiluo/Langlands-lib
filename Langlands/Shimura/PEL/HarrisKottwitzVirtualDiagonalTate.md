# The away Tate module of the diagonal summand

Let $M=K[\gamma]$ for a regular rational similitude in the division algebra $A$.
Take a virtual reference and a splitting of its diagonal projector with image $B$.
Such a splitting exists by `RationalIdempotentImage.nonempty` and
`VirtualReference.diagonalEnd_idempotent`. The reference action of $M$ restricts
to `VirtualReference.diagonalAction` on $B$ since it commutes with the projector.

Write $H$ for the ring of finite adeles away from $p$. Given any of the reference
bimodule frames $\eta$, `diagonalTate` gives an $H$-linear isomorphism
$\xi:H\otimes_{\mathbf Q} M\to V^p B$. After applying the Tate map of the
inclusion, $\xi$ agrees with $\eta$ on this subalgebra. The restricted action
of $M$ corresponds to right multiplication by $1\otimes b$ for each $b\in M$.

The linear argument `diagonalFrame` works over any commutative rational
algebra. Compose the restriction of the frame with the projection. Composing
back with the inclusion recovers the restriction by `diagonalEnd_frame`, so
the resulting map is injective by flatness over the rationals. Every vector
from the summand maps to a fixed vector and therefore arises this way.
On the away Tate module the splitting identities and equivariance follow
by functoriality on rational homomorphisms.
