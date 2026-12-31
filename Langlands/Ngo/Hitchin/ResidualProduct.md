# The residual action in the geometric product formula

In the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 4.15.1, p. 85, one first divides the reduced local factors by
lattices whose images in the global Picard stack are trivial. The construction
here describes the remaining action in scheme coordinates, using a frame to
present the global Picard stack as in `FrameQuotientStack`.

`DiscProduct.ResidualProduct` takes a scheme $Y$ over $S$ with a left action
of a group scheme $D$, a frame group $M$, a commutative group scheme $E$,
and homomorphisms $g:D\to E$ and $i:M\to E$. The intended $Y,D$ are the
products of the local Springer and Picard quotients, and $E$ represents
framed torsors. In these coordinates gluing must descend to $g$ with values
in the **framed** group. This additional requirement is part of using this
presentation. The construction neither produces such lattices nor identifies
the supplied data with the geometric factors.

`shift_mul` proves that $i(m)/g(d)$ is multiplicative. Pairing the given
action on $Y$ with translation by this element gives `action` on $Y\times_S E$.
On every test scheme `act_lift` computes
$$
(d,m)\cdot (y,z)=(d\cdot y,\ i(m)z/g(d)).
$$
The inverse gluing in this expression gives the contracted product convention.
`labelsEquiv` identifies pairs satisfying $d\cdot y=y'$ and $i(m)z=z'g(d)$
with transporters in $D\times_S M$, by projection to both factors.

`quotient` is the fppf torsor quotient for this action. For affine $D,M$ and
separated $Y,E$ it has affine diagonal. When $D,M$ are also smooth it is an
Artin stack. The proofs use stability of these properties under products and
the general quotient diagonal, descent and chart theorems. They do not assert
properness or the Deligne–Mumford property.
