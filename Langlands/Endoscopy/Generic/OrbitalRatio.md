# Centralizer volumes in a comparison of twisted orbits

`OrbitalRatioStatement` compares two terms in twisted transfer at different
scales. It is a consequence of the transport in `TwistedOrbitalConjugation`
and the reciprocal scaling of compatible measures in
`QuotientCompatibleScaling`.

Let $G$ be locally compact, second countable and Hausdorff, with Haar
measure $\mu$ and continuous endomorphism $\theta$. Move $y,z$ to
$y'=p^{-1}y\theta(p)$ and $z'=q^{-1}z\theta(q)$. Assume their new twisted
centralizers coincide. At the original points use right invariant centralizer
Haar measures $M,N$ and quotient measures $Q,R$ compatible with $\mu$.
Suppose the values of $h$ along the orbit of $z'$ are $c$ times those of
$f$ along the orbit of $y'$ at the same conjugators. For every set $W$ in
$G$ the comparison reads

$$
 N_{\mathbb R}(qWq^{-1})\, O_z^R(h)
 = c\, M_{\mathbb R}(pWp^{-1})\, O_y^Q(f),
$$

where the volumes are taken in the respective centralizers. Real volumes
use `Measure.real`, with infinite measure sent to zero. The integral has
Lean's totalized meaning. In a transfer application one can use a compact
open neighborhood of the identity to get finite positive volumes and
cancel. The comparison itself requires no division or nonvanishing.
