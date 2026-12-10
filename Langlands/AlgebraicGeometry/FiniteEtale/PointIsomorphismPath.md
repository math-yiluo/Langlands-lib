# Finite étale paths induced by point isomorphisms

The fibre of a finite étale cover at a geometric point is the set of
maps over the base from that point to the cover.
`fiberFunctorPointIso` turns an isomorphism of points into a path
of fibre functors by precomposing each such map with the inverse
isomorphism. Its component formula is `fiberFunctorPointIso_hom_app`.

`pathPushforward_fiberFunctorPointIso` shows that pushing the path along
a base morphism gives the path of the same isomorphism viewed over the
new base. This follows by evaluating on the pulled cover and composing
with its projection. The projection commutes with precomposition by
associativity.
