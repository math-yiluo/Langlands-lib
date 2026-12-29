# Descent of the corrected defect

`centralDefect` proves `CentralDefectStatement`, the cochain calculation of
Kaletha, *Covers of reductive groups and functoriality*, (2.6.2) and (3.1.4).

The hypercocycle equation at $(1,1)$ and normalization of $z$ give $c(1)=1$.
Choose an extension to $Y$ for every complex character of $N$ using
`Topology.exists_complex_character_extension`. Divide the extension of
$c(\sigma)$ by the chosen extension of $1$. This gives a normalized lift
and preserves local constancy.

Pullback by $g$ is injective since $g$ is surjective. A character trivial on
$f(N)$ kills the kernel of $g$, so `MonoidHom.liftOfSurjective` gives its
factorization through $M$. Composing with a fixed inverse on the image of
pullback preserves local constancy for families of such characters.

For every lift $l$, equivariance of $f^*$ and $\partial c=f^*z$ show that
the corrected factor kills $f(N)$. Its local constancy follows from that of
$z,l$ and the action on $Y$. After factoring through $M$, check normalization
and the cocycle identity by pulling back along $g$. Evaluating the latter
identity on one lattice element reduces it to the identity for $z$ and
cancellation of the lift values. Injectivity also gives uniqueness.

For two lifts the ratio $l^{-1}k$ kills $f(N)$. Factor it in the same way,
read the resulting cochain $b$ on the analytic dual, and pull back the
transition identity along $g$. The two sides agree after expanding the
corrected factors and cancelling. Composing with $q$ uses $q(wv)=q(w)q(v)$
and gives the transition from the twist attached to $l$ to that attached to
$k$. The ratio already determines $b$ by injectivity.
