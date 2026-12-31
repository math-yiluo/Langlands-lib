# Marked frame coordinates of the disc product

Consider the product in `DiscLoopProduct` on a family of curves, with
reference sections on the discs. Assume the stabilizer evaluation gives
a gerbe presentation over the specified open, and the parameter on the
complement of the modifying discs lands in an open whose inverse image
lies there. Take a test mapping to this complement and a point of the
restricted reference bundle over that test. The frames considered here
are the bundle points with the field of this reference point.

`gerbeFrameTest` evaluates the framed action on the complement, taking
for reference the unit torsor with its distinguished section. The band
supplies regularity and field conjugacy from the gerbe supplies the local
relatedness required in `higgsFrameTest`.

`loopFrameCoordinates` takes the discrete Picard and Springer equivalences
and applies `FrameTest.coordinates` with `gerbe_loopSmul` for compatibility
with translation. In particular, in each chart preservation of the field
frame along a discrete arrow is equivalent to the torsor frame equation
for its gluing isomorphism. The pair is obtained by gluing Springer
modifications and twisting, and the translating object by gluing Picard
modifications. `loopFrameCoordinates_pair` and `loopFrameCoordinates_glue`
are the defining equalities with `loopProductMap` and `loopGlue`. Thus
with the puncture sections the covering property of `orbitPresentation`
gives `loopFrameCoordinates_cover`.

When the test comes from a mark, `loopFrameCoordinates_marked` identifies
the translating torsor with its section with `markedLoop` of `DiscLoopMark`.
Indeed both use the inverse gluing frame applied to the unit section and
evaluated at the mark. This identification is independent of the chosen
reference bundle point.
