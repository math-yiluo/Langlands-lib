# A finite splitting criterion for the ordinary correspondence

Use the finite Galois splitting data of [geometric matching](FiniteMatch.md)
for an affine torus $T$. Suppose $W$ is a topological group, $\ker q$ is
open in $W$, and $F$ carries a topology. For each cocharacter $\nu$ over
$K$, define `normProbe` by
$$
 P_\nu:\ker q\to T(F),\qquad n\mapsto N_{K/F}(\nu(r(n))).
$$
Assume that an abstract complex character $\chi$ of $T(F)$ is continuous
if and only if every $\chi\circ P_\nu$ is continuous.

For continuous $\chi$ and any algebraic extension $\varphi$ to $T(K)$,
`continuous_factorDual` proves continuity of $Z_\varphi$. Its coordinates
on $\ker q$ are $\chi\circ P_\nu$. Right translation to an open coset
multiplies the cochain there by a constant, by triviality of the kernel
action and the cocycle identity.

Assume further that $r$ is surjective, the pushed-out section cocycle
represents a Tate class, and every ordinary cocycle is trivial on $\ker r$.
Then `exists_ordinary` constructs a homomorphism satisfying
`IsOrdinaryTorusLLC` and matching each cocycle. Indeed, choose its unique
abstract character by `existsUnique_matches`. The [kernel formula](FiniteMatchLaws.md)
makes the composites with $P_\nu$ continuous, so the hypothesis gives
continuity of this character. The product, fibre and boundedness laws
follow from the corresponding matching identities. For surjectivity,
extend any continuous character algebraically and take the continuous
cocycle $Z_\varphi$. Its own matching character agrees with the restriction
of $\varphi$, using the identity as conjugating element.
