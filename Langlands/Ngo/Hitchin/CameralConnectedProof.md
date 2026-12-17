# Connectedness of the cameral curve over a splitting cover

`cameralConnected` proves `CameralConnectedStatement`. For a generically
regular parameter with $\deg D>2g(X)$, both the cameral curve and its
pullback to a connected finite étale splitting cover are connected.
This is the connectedness assertion of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), Proposition 4.6.1,
pp. 63–64. Ngô uses a Galois splitting cover and a connectedness theorem
of Debarre. The argument here works directly with any such connected
splitting cover, using intersections of Weyl translates at zeros of roots.
It requires no smoothness of the cameral curve.

## A common fibre for both sides of a separation

Write $R\to X$ for the splitting cover. It is surjective since it has
nonempty open and closed image in the connected curve. The family of $X$
over the identity of the field spectrum projects isomorphically to $X$.
Pulling $R$ back along that projection gives a scheme $P$ isomorphic to
$R$, with the induced section of the outer torsor. Paste the two pullback
squares to present the split cameral curve $Z$ over $P$ as the pullback
of `E.twistedCover D` along the parameter on $P$.

By `toralTwistCover` and preservation under the line bundle twist and
base change, $p:Z\to P$ is finite, flat and surjective. The base $P$
is locally Noetherian, so $p$ is open as well as closed. Thus every
nonempty clopen subset of $Z$ meets every fibre (`meets`).

The inverse image in $P$ of the regular open is nonempty by generic
regularity and surjectivity. Its image under the étale map $P\to X$ is
open, so it contains the generic point of the integral curve $X$. Choose
a point $b$ of this regular inverse image over that generic point. If a
clopen $U$ and its complement were both nonempty, we could choose one
point from each over $b$. In `pair`, the residue field $K$ of a point of
$Z\times_P Z$ over this pair gives two maps
$l,r:\operatorname{Spec} K\to Z$ with identical composite to $P$.

## Comparing the lifts

The Weyl action and its simple transitivity on the regular locus come
from `toralTwistWeyl` and `toralTwistTorsor`. In `transitive`, a line
frame over the field spectrum identifies the twisted maps with their
untwisted versions. The outer frame identifies the Weyl group scheme
there with a constant finite group scheme. A field point of the latter
factors through a single summand (`constant`). Hence one Weyl element
$w$ takes the toral coordinate of $l$ to that of $r$.

In `same_side`, take the schematic image $Y$ of $l$ in $Z$. This scheme
is integral and finite over $X$. Its closed image in $X$ contains the
generic point, so it surjects onto $X$. In particular $Y$ is proper over
the field, and `isField_of_universallyClosed` shows that its global
functions form a field. The image of $Y$ in $Z$ is connected and meets
$U$ at the point of $l$, hence lies in $U$.

## Intersections at root zeros

`translate_mem` considers any lift from $Y$ to $Z$ over the fixed map
$Y\to P$ whose image lies in $U$. For a root reflection, invariance of
the twisted cover lets us use the pullback square to construct the
reflected lift. By `toralWallSection` the root gives a section of the
pullback of $D$ to $Y$, and at a zero the reflection fixes the toral
coordinate. The degree bound, surjectivity onto $X$ and the field of
global functions give a rational zero by `wallSection_has_zero_of_isField`.
The two lifts agree there since their projections to $P$ also agree.
The reflected image is connected and meets $U$, hence lies in $U$.
Induction on the Weyl group extends this conclusion to every $w$.

Apply this to the inclusion of $Y$ and the element comparing $l$ and
$r$. By naturality, restricting the translated lift to the original
field point gives $r$, contradicting the choice of its image outside
$U$. This proves preconnectedness. Surjectivity of $p$ gives nonemptiness,
so $Z$ is connected. Finally the projection from $Z$ to the original
cameral curve is a base change of a surjection. Its continuous image
gives the other connectedness assertion.
