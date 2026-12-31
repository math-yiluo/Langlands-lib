# Full centralizers under geometric conjugacy across components

The stable product construction in Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, uses local stable classes. To assemble a regular class from local representatives, regularity must hold on the entire stable class modulo the central torus. This module proves the needed invariance from the frame and group scheme definitions in `Frame`, `OrbitalClasses` and `RegularProjectionFibre`.

## Strong regularity

`Frame.frame_point` identifies the map of base points of the recovered isomorphism over the cover with the given frame map. This uses naturality for the canonical isomorphism from the cover to the image of its own terminal test. `Frame.adjusted` composes that isomorphism of group schemes with an inner automorphism. `adjusted_point` computes the effect as conjugation after applying the frame.

For geometrically conjugate points, choose a conjugator making the adjusted map send one lifted point exactly to the other. Point centralizers commute with base change. Transporting the representing closed subgroup along the adjusted map and using uniqueness of representatives gives `centralizer_transport` for the full centralizers. Torality survives field extension and descends, which gives `centralizer_torus`.

A rational point commutes with itself and therefore lifts to a rational point of its full centralizer. If this group is a torus, the torus image lemma gives semisimplicity in every algebraic matrix representation. Thus torality alone here implies strong regularity. This proves preservation of strong regularity under geometric conjugacy. Multiplication by a rational point of the central torus leaves the centralizer functor unchanged, since the multiplier commutes with every test point.

## The stabilizer modulo the central torus

`CentralTorus.freeLift` expresses triviality of the geometric central stabilizer. A common central multiplier cancels from the conjugacy equation. Across components, apply the frame to a conjugacy between a lift and its central translate. Frame compatibility identifies the translating point with the same torus point in the other component. The conjugator relating the lifts also relates their translates by centrality. Hence freeness transfers. Combining the two arguments gives `RegularOrbit.RegularAt.of_related` at each place.
