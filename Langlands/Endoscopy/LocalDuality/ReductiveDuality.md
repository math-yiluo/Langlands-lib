# Local duality for quasi-split groups

Let $F$ be a nonarchimedean local field, $K$ a separable closure, and $G$ a
quasi-split group. Write $M=\pi_1(G)$ for the integral algebraic fundamental
group with its Galois action and $A=(M_\Gamma)_{\mathrm{tors}}$. In the
character module description the fixed points of the complex dual centre
are the Galois-invariant characters $M\to\mathbf C^\times$. This uses the
full quotient by the coroot lattice, including its torsion. `Components`
uses the topology induced by evaluation at all elements of $M$. Comparison
with a particular pinned presentation is a separate identification.

`ReductiveDualityStatement` states the following assertions.

* The pointed set $H^1(F,G)$ of classes admitting a locally constant
  representative and the component group of the fixed dual centre are finite.
* There is a unique bijection $d:H^1(F,G)\to A$ satisfying
  `IsReductiveClassMap`. Its value is the image of a cocenter invariant
  through a z-extension as in `HasReductiveInvariant`. It takes precisely
  the neutral class to the identity. Transport along $d$ gives a commutative
  group on this same set. `ReductiveCharacters` takes its complex characters.
* The component group maps isomorphically to `ReductiveCharacters` by the
  unique map taking the component of $\kappa$ to the character
  $x\mapsto\kappa(d(x))$, where the invariant character descends to
  coinvariants before restriction to $A$.
* Any homomorphism between such groups induces a multiplicative map on
  cohomology. In these coordinates it is induced by the homomorphism on
  algebraic fundamental groups.

This is the character module formulation of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §1.6.1, p. 15. The z-extension normalization follows
Kottwitz, *Stable trace formula. Elliptic singular terms* (1986), Theorem 1.2,
pp. 368–370. That theorem treats characteristic zero, with the bijection for
$p$-adic fields and functoriality for normal homomorphisms. Here the group
may be ramified, the field may have positive characteristic and the
homomorphisms are arbitrary.

`ReductiveDualityReductionStatement` states how to obtain the assertions
from component duality, torus duality, `ReductiveInvariant` and
`ReductiveSurjectivity`. The latter two give a natural bijection. Applying
torus normalization to a maximal torus inclusion identifies the neutral
class. Restriction to torsion followed by transport along the bijection
then gives the stated character isomorphism.
