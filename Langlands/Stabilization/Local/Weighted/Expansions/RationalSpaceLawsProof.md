# Pullback of the logarithmic class spaces

`rationalSpaceLaws` proves `RationalSpaceLawsStatement.{u}` for every
universe `u` of the local field $F$. The comparison implements the change
of roots in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.3.3, pp. 282–283 and II.3.4, p. 284, using the space
properties of II.3.1, pp. 276–279. Normalization: a single positive
denominator $N$ is used for all the characters, so a numerator $m$ stands
for the rational character $m/N$ and the integral lattice $J$ represents
the rational lattice $N^{-1}J$. Germs are taken for the filter of
neighbourhoods of one intersected with the almost everywhere filter of a
Haar measure on the split torus, so Haar measure enters only through its
null sets. The absolute value $|\cdot|_F$ is residue normalized.

The equivalence `e` of `powerChart` acts by precomposition with
$P(t)=t^N$. For a finite family of numerators, intersect the
neighbourhoods of one on which $(m/N)(P(t))=m(t)$. On that neighbourhood
the logarithm of $|x-x^{-1}|_F$ for each rational character becomes the
corresponding integral factor, so the identity of products holds in the
almost everywhere germ space. Describing both images of spans on their
generators proves the equality of `rationalU F N S n J` and `U F S n J`
under `e`. The product computation also applies to an unordered basis.
Linearity gives the comparison of class sums with the original scalar
weights unchanged, and `classSum_mem` together with injectivity of `e`
gives membership of the rational class sum in the rational space.

Finite dimension is transported along the restriction of `e` to each
space. Injectivity of the induced map on submodules gives restriction of
the root set, from the corresponding property in `germSpace`, and the rank
zero identity, where `e` fixes the constant one. Finally, if the radius
$d$ is eventually bounded by $C$ times the coordinate radius, then
$d\circ P$ is eventually bounded by $C|N|_F$ times the coordinate radius,
by the radius formula of `powerChart`. That theorem also shows that
$d\circ P$ is a radius and transports the power saving against the
constant. Applying `classSeparation` to $f\circ P$ in the integral class
gives a zero germ and a zero constant, and injectivity of `e` carries the
zero germ back to $f$.
