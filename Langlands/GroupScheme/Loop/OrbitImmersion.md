# Change of group and extension of the projected frame

Let $i:H\to G$ be a monomorphism on the underlying schemes over the
original disc, with both group schemes affine and the target flat and
locally of finite presentation. Given the existence of torsor twists as in
`Loop.MapGroup`, consider `extendClass ht i A` on the isomorphism classes
of framed torsors. These results express the change of group in terms of
orbit projections as defined in `Loop.OrbitFibre`.

`extendClass_injective` assumes that the torsor of each framed target class
has such a projection to a scheme separated over the disc. If two classes
map to the same framed $G$-torsor, transport their maps along $i$ to that
torsor using the frame-preserving isomorphisms. The resulting sections of
the orbit space both restrict to the projected frame. They agree because
the inclusion of the puncture is scheme-theoretically dominant and the
orbit space is separated over the disc. `OrbitProjection.compare` identifies
the two reductions preserving their frames.

`mem_range_extendClass_map_iff` takes one framed $G$-torsor $x$ and an orbit
projection $q$ of its torsor. For any change of coefficients, the new class
is in the image exactly when the projected punctured point of the original
class extends to the new disc. Indeed, a reduction gives the required
section by descent. Conversely a section gives the subgroup torsor by
pullback, and the condition on the puncture lifts the frame to that torsor.
The projection after a coefficient change is obtained by pullback and
transport along the comparison isomorphisms of the disc groups. The
pullback adjunction identifies its value at the new frame with the
restriction of the original projected point. An absolute extension to
the new disc is automatically over the old disc, by schematic dominance
of the puncture and separatedness of the old disc.

This is a direct torsor argument for the reduction step of the immersion
criterion. It applies `DiscExtension` to the orbit space of the given
torsor, so no triviality on the disc is required.
