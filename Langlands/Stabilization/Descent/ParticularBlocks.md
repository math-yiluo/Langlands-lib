# Common blocks for the Galois action and the twist

Mœglin and Waldspurger take the twisting class to be trivial and the maximal
endoscopic element to be the pinned dual automorphism in III.6.2, pp. 381–382.
They use this representative for the exceptional auxiliary computation in
VII.9.7, p. 931. The sources are *Stabilisation de la formule des traces
tordue*, `moeglin-waldspurger-2016-twisted-stabilization-1` (SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2` (SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

`ParticularDual.BlocksStatement` specifies an intermediate matrix construction
for this choice of representative. The block construction comes from
`Elliptic.DualModelConstruction` and the conventions of `Endoscopy.MW.MatrixTriplet`.
It applies over a number field to an affine group scheme locally of finite
type with Galois pinning data $d$ and an automorphism $\theta$ of finite
geometric outer order.

The first assertion gives a finite group $Q$ of block indices, a homomorphism
$\varphi$ to the based automorphisms, a homomorphism $q$ from the absolute
Galois group to $Q$, and $p\in Q$ commuting with its image. The star action
is $\varphi\circ q$ and its kernel is contained in the kernel of $q$.
The element $p$ acts by the inverse of `pinnedTwist d θ`, as required when
passing to the dual. `Blocks.coordinates` uses the L-group `lgroup` built
from $\varphi,q$ and the matrix `blockShift` by $p$.

For an existing global triplet $X$, `Uses X d` requires equality of the
pair `selected X` consisting of its Galois L-group and its twist matrix
with such a pair of coordinates. The second assertion applies to each
specific witness $B$ of this equality. It gives a `Chart X d` on the given
Weil pullback, with representation `bigRep` for $\varphi$ and section
matrices the shifts by $q$ of the projected Weil elements. The equalities
use `HEq` because the matrix sizes are indexed by the constructions.
The kernel condition makes the section matrix one whenever the projected
Weil element acts trivially on the based datum. Existence of a global
triplet with these coordinates is a separate question.
