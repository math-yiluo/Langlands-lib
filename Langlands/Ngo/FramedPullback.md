# Pullback comparison in a frame

`FramedMap` records a map over a base and a map over a new base with natural
bijections of source and target points in every frame of an étale torsor.
The bijections must intertwine the maps. These are the properties needed to
compare the section orbits in the split and twisted Lie schemes.

Over a test scheme with a frame, the two pullbacks along corresponding
points are isomorphic. On each further test, a point of the pullback is a
lift through the original map. The source bijection restricts to a bijection
between lifts by the commuting square, naturality of the target bijection,
and its injectivity. Naturality in the further test follows by projecting
to the source and using naturality of source coordinates. Yoneda yields the
isomorphism over the test scheme.

The ranges of the second projections are equal by this isomorphism. The
scheme pullback range formula gives the equality of inverse images of the
two ranges. To transfer smoothness, take the étale cover of the new target
obtained from a trivializing cover of the torsor. Each covering map has a
coordinate in its frame. The corresponding pullback of the original map
is smooth by base change, so smoothness descends to the new map.
