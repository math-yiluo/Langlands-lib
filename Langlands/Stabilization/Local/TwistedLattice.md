# The lattice of twisted heights

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.1–3, pp. 935–937 and 940, use the translation lattice
of the affine height space and the corresponding periods on the dual
side. `TwistedLatticeStatement` identifies the height group of the
normalized orbital chart with a lattice in the real Levi space.

Fix a nonarchimedean local field of characteristic zero, a twisted
source $M$ with its chosen rational origin, a root realization and
`LeviTorus` data for the twist on the rational points of $M$. These
data supply a split torus and the character restriction conditions for
`LeviTorus.project`. Let $H$ be the ordinary local logarithm followed
by this projection to the real span of the torus cocharacters.

Assuming `ProjectedLatticeStatement` and
`ReductiveRationalPointDensityStatement`, the image of $H$ is discrete
and is the integral span of a real basis. There is an additive
isomorphism from `HeightImage M.α` onto this image carrying the twisted
height of every rational point $x$ to $H(x)$. Thus both coordinate
systems cut out the same fibres.

The distinction between the two definitions of fixed characters matters
here. `twistedLog` uses equality of algebraic characters under pullback.
The torus pairing tests invariance on rational points. Zariski density
on the reduced source identifies these conditions, and the fixed
characters separate the projected vectors. This explains why the full
lattice assertion belongs in the projected real space, even though the
orbital chart records a coordinate for every fixed character.
