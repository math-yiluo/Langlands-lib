# Paired descent of a regular toral vector

Let $K\subset L$ be fields with a homomorphism $\pi$ from the automorphism
group of $L/K$ to the finite group of a paired Levi datum. Suppose the two
character lattices agree at the prime $p$ under the rational pullback
$u=\psi^*$, that $L$ has characteristic $p$, and that the first ambient Weyl
order is prime to $p$. Start with a regular toral vector $X$ over $L$ and
its corrected Galois action $T$ in the first Levi Weyl cosets.

`ToralGaloisAction.partner_nonempty` supplies a `Partner` over $L$. Its vector
$Y$ is determined by the integral graph of $u$. It is regular since, after
clearing the scale of each matching root, the coefficient of the first root
value is nonzero in $L$ by the prime bounds in `PairedRootOrders`.

For each field automorphism $s$, transport the Weyl correction of $T(s)$ by
`leviPartnerRight` and compose it with the second original action at $\pi(s)$.
The result $b(s)$ satisfies $T(s)_{\mathbb Q}u=ub(s)_{\mathbb Q}$. This
identity determines the integral automorphism by injectivity of the character
lattice in its rationalization. Applying uniqueness to the identity and to
products proves the homomorphism laws. Both $Y\circ b(s)$ and $s\circ Y$
are paired with $X\circ T(s)$, so uniqueness on the graph proves the
evaluation law. This argument requires no division by two.

`Partner.elliptic` transports Levi ellipticity of an individual element.
Choose a common denominator $n$ prime to $p$ and let $g$ be the integral map
realizing $nu^{-1}$. Given a $b(s)$-invariant integral form $f$, the form
$f\circ g$ is $T(s)$-invariant, hence vanishes on the first Levi roots by
ellipticity. If $u(\beta)=(a/d)\alpha$ for a matched pair of Levi roots,
then $a g(\alpha)=dn\beta$. Evaluating $f$ and cancelling the positive
integer $dn$ proves $f(\beta)=0$. This derives the second ellipticity test
from the first without extending the field.
