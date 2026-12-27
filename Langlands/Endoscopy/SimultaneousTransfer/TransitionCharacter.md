# The transition function on simultaneous lifts

`TransitionCharacter.transition` constructs the multiplier used by
[Transition](Transition.md) from a continuous character and one prescribed
value. The transformation law is the one in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.5 pp. 35–38,
especially (i) on p. 38 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

Let $E,B$ be two auxiliary extensions, with projections $\pi_1,\pi_2$.
Write the identification of the base charts as $I(x)=i(x)d$, where $i$
is the map of rational points of a group isomorphism. The two spaces are

* `ChartIso.fiberGroup`, the subgroup of pairs $(a,b)$ satisfying
  $i(\pi_1(a))=\pi_2(b)$, and
* `ChartIso.fiber`, the space of pairs $(p,q)$ satisfying
  $I(\pi_1(p))=\pi_2(q)$.

The projection of the second extension is onto, so the latter space is
nonempty. The group acts on it by left multiplication. For any two
simultaneous lifts $x,y$, the offset $d$ cancels in the displacement
$xy^{-1}$, which therefore belongs to the subgroup.

`TransitionCharacter` takes a continuous complex character $\lambda$ of
this subgroup with restrictions $\chi_1$ and $\chi_2^{-1}$ on the central
tori. For a lift $o$ and $c\in\mathbb C^\times$ the multiplier at $x$ is
$\lambda(xo^{-1})c$. Its ratio at $x,y$ is $\lambda(xy^{-1})$,
independent of both choices. The identity $(xy^{-1})(yo^{-1})=xo^{-1}$
gives this ratio, the transformation rule under each central torus, and
uniqueness on simultaneous lifts for the prescribed value at $o$. The
function is set to one off this locus.

To prove relative local constancy, intersect the open subgroup basis of
the product of rational point groups with the fiber product. A continuous
complex character is locally constant on this nonarchimedean group.
Pull a neighborhood of the identity in its kernel back by displacement
from a fixed simultaneous lift and take an open rectangle inside the
resulting neighborhood in the ambient product. This supplies the local
condition of `Transition`, hence its isomorphism of auxiliary test spaces.
The construction leaves the source of the character and the value imposed
by absolute factor normalization as inputs.
