# From a loop to the component of a global torsor

`Langlands.Ngo.Hitchin.discLoopClass` proves
[`DiscLoopClassStatement`](DiscLoopClass.md). Fix the disc and a smooth
affine commutative group scheme $J$ on the curve. Apply
`cartierPatchingStatement` to the [Cartier patch](DiscCartierPatch.md)
of the disc. The resulting equivalence of torsor groupoids allows us to
glue two trivial torsors with any specified loop as transition. The disc
frame equals the loop acting on the complement frame on their overlap.

`effective` obtains such a modification by `Modification.exists_modification`.
For any two modifications with that transition, `Modification.unique_hom`
gives a morphism preserving the frames. Their Picard component classes
therefore agree. This proves `component_eq` for the class of a chosen
modification and shows why it computes every modification of the loop.

The two pairs of frames for loops $x,y$ give frames of the contracted
product. Equivariance in each factor gives the transition $xy$, so the
class of $xy$ is the sum of the classes. Taking $x=y=1$ and cancelling
shows that the identity has class zero. `classHom` expresses this as a
group homomorphism with codomain written multiplicatively. A section on
the disc changes the disc frame of a modification with identity transition
and leaves the torsor unchanged. Its loop thus maps to the identity.

Finally, extend the structure group along any morphism $J\to H$ of such
groups and transport the two frames by the equivariant map to the extended
torsor. Naturality of the base change adjunction identifies the resulting
transition with the image of the original loop. Applying `component_eq`
again proves `natural_class`, the compatibility with the Picard component
map. These homomorphisms and their properties form a `LoopClassMap`.
