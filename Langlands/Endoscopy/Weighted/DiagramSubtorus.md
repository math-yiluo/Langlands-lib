# Recovering the target center in a pinned diagram

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.7(1), pp. 10–11 and II.4.4–8, pp. 303–309, especially II.4.7(4)–(6),
p. 308, motivate comparing translations through the diagram of tori. The
construction here derives the target coordinates and the exceptional
characters needed by `DiagramData` from the source coordinates, ellipticity
and an inclusion of tori.

For pinned centers `V`, `quotientMap` is the torus morphism whose pullback
is `V.W.lattice`. The identity `quotientMap_eq` follows by testing on every
character and using the pullback in each change of pinning. `MapsCenter`
asks for a morphism between the split tori such that the composite of the
source inclusion and this quotient map factors through the given target
inclusion. Thus any character trivial on the target subtorus pulls back to
one trivial on the source center.

## Construction

`DiagramData.ofSubtorus` uses a diagram cover with its root table, lifts of
the target action, the twist in the source action of finite image and the
Levi center index condition `LeviElliptic`. Source character coordinates
intertwine the twist and realize both the absolute roots and the source
center map from the projected chart. `targetCoordinates` induces the
absolute target coordinates. In them, the target inclusion must be a
closed subgroup, kill the indicated Levi roots on restriction and give the
same restriction on each orbit of the star action (`FixedSubtorus`).

Choose a preliminary basis of the target cut lattice. `rank_of_elliptic`
and `Diagram.vanishing` identify vanishing on this cut with vanishing of
the pullback on the source cut. Suppose a character restricts trivially
along the given target inclusion. By `MapsCenter` and compatibility of the
induced coordinates with pullback, it pulls back to a character trivial
on the given source center. The source center map realizes every integral
direction, so `HasDirections.detects` gives vanishing on the source cut.
Consequently this character vanishes on the target cut. This kernel
inclusion suffices for `FixedSubtorus.centerBasis` to recover the target
basis, and `eq_centerMap` identifies the resulting map with the supplied
inclusion. Applying `rank_of_elliptic` with the recovered basis gives the
rank equality for `DiagramData.ofCover`.

`torusRoots` takes the finite image of the absolute roots by restriction
and erases zero. `centerMap_pull` and the formula for the cut characters
prove `torusRoots_centerMap`. Hence `DiagramData.characters_eq` expresses
the target exceptional set using the actual inclusion. No target basis
is needed to specify this set. The argument assumes `MapsCenter` and
does not construct the geometric diagram or the orbital integrals.
