# Proof of descent at all imaginary twists

The theorem `CompactSpectrum.compactPhiDescent` proves
`CompactPhiDescentStatement`. The statement has two parts:
`InducingFamily.characterDescent` proves `CharacterDescentStatement` for
one inducing family, and the map identity `MapDescentStatement` follows
from it. The argument follows Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2: the descent formula VIII.1.3(2),
pp. 939–940, and its use for VIII.1.4(1)–(3), pp. 941–943.

**Restriction at one lattice point** (`DescentTerm.restrict`).
`chamberSum_restrict` holds for arbitrary weights. Multiply the weights
by the indicator of a single lattice point $x$. This commutes with
`restrictWeights`, the sum of the weights over fibers. The outer sum now
reduces to the point $x$ (the auxiliary lemma `isolate`). So the
restriction identity holds coefficient by coefficient. The phase of an
imaginary twist at $x$ is common to all chambers (`summand_twist`), so
the same identity holds for the twisted sum. This is the contour shift
and the summation of the weights $\omega_{\tilde S}$ over
$\tilde S\cap\tilde L = \tilde S'$ in the proof of VIII.1.3(2).

**The character identity** (`characterDescent`). Choose one multiple
$t\,w_P$ of the original directions deep enough for all the pole lists,
including the one on the left. This is possible because each list lies
on ambient coroot rays (`DescentTerm.ambient`). For such a list,
`chamberInversion` makes the shift $t\,w_P$ deep for all large $t$, and
there are finitely many conditions. On these contours apply the
original identity `WeightedIdentity`. The untwisted integrands are
integrable by `ClearsAt.integrable`, so the finite sum passes through
the integral (`WeightedIdentity.summand_eq`). Then restore the phase
for the twist. `chamberInversion` also gives finite lattice support for
each term with the ambient weights
(`DescentTerm.support`). This justifies interchanging the lattice sum
with the finite sum. Move the left side back to its defining contours
with the third part of `compactCharacter`. Then apply the restriction
identity to each term on the right.

**The map identity.** Evaluate the proposed identity
$T \circ \mathrm{pre} = \sum_j d_j\,U_j$ at each test and apply the
separating family of traces. The identities `Represents` for $T$ and
the defining traces of the $U_j$ reduce it to the compact character
formula just proved.
