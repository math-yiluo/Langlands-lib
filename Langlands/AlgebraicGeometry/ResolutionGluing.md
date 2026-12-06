# Gluing resolutions over the smooth locus

`SmoothLocusResolution.glue` applies relative gluing over a locally directed
open cover. The input is a model over each cover member, with cartesian
transition squares, and the smooth-locus resolution properties on each local
model. Mathlib's `Scheme.Cover.RelativeGluingData` implements the relative
gluing construction of the Stacks Project, Tag 01LH. Its base-change squares
recover the local models from the glued morphism.

Smoothness is local on the source, and properness is local on the target.
The smooth locus commutes with the open inclusions of the cover. Restricting
the base-change squares to the smooth locus therefore identifies the pullbacks
of the glued map there with the local isomorphisms. The cover criterion for
isomorphisms gives the global isomorphism. Each point of the glued scheme is
in the image of a local model. Continuity takes the closure of the inverse
image of the local smooth locus into the closure of the inverse image of the
global smooth locus, which gives the density clause.
