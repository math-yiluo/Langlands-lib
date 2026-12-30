# Comparing rational class offsets modulo torus units

This is a descent step for Halleck-Dubé, Lemma 16.21, pp. 159–160.
It refines `PairOffsetDescent` using `ConjugatedCosetDescent`. Write
$L$ for the inertia fixed field, $T$ for the pinned torus over $L$,
$K$ for the integral Levi subgroup, $d_c$ for the change of coordinates
of class $c$, $o_c$ for its offset and $\beta$ for the action `act`.
Assume the integral Levi data and unramified toral coordinates.

The set `offsetIntertwiners` consists of the $a\in T(L)$ satisfying
the following condition for every $\sigma$.

$$a^{-1}o_c(\sigma)\beta_\sigma(a)o_{c'}(\sigma)^{-1}\in K.$$

Then `lift_intertwiner` gives $t\in T(L)$ with $a^{-1}t\in K$ satisfying
$o_c(\sigma)\beta_\sigma(t)=t o_{c'}(\sigma)$ for all $\sigma$.
Consequently `offsetIntertwiners_nonempty` identifies the existence of
such an $a$ with $c=c'$.
Taking $c'$ distinguished removes the last offset from the test.

Indeed `act` on $T(L)$ agrees with the action by the integral normalizer
from `PairNormalTransport`, so it preserves torus units. In the coordinates
of any $d_c$ the additional conjugation by $o_c$ is trivial on the torus.
The pinned torus model is smooth with connected fibres, and its inclusion
is closed by `ToralUnramifiedTransport`. Its units therefore map onto
$K\cap T(L)$. Descent applies with the diagonalizer $d_{c'}$.

Put $m=d_c^{-1}ad_{c'}$. Conjugating $m^{-1}\sigma(m)$ by $d_{c'}$
gives the displayed expression, so the coset of $m$ modulo the transported
units has a rational representative. Moving this unit correction back
through $d_{c'}$ gives the required $t$ by `intertwine_iff`.
