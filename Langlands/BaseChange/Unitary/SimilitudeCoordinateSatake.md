# Satake integrals under coordinate isomorphisms

`SimilitudeCoordinateEquiv.pullback` composes a Schwartz–Bruhat function with the group homeomorphism. It preserves bi-invariance because the level subgroups correspond. The restrictions of the group map to the torus and radical are topological group isomorphisms as well.

The three Haar measures are normalized on the group level and its intersections with the torus and radical. Each of these sets corresponds under the respective map. `KottwitzLocal.eq_map_symm_of_measure_eq_one` thus identifies the measures. The radical equivalence conjugates the two automorphisms given by a torus element and its image, so `mulEquivHaarChar_conj` gives the same Borel modulus. Two changes of variables in the defining integral now prove `satake` for any corresponding pair of characters.

For `SimilitudeDatumEquiv`, compatibility with the ordered norm gives compatibility with the torus norm after applying the injective base change map. `character` transports unramified characters by composition with the inverse torus map. The two integral identities for a character and its norm pullback therefore give `normPair`, preserving `IsNormPair` under pullback of both functions.

This change of coordinates derives from `SimilitudeSatake` and `SimilitudeDatumEquiv` for the normalized spherical comparison in Clozel (1990), §6.1, pp. 282–285 and the local norm setting of Kottwitz (1986), §4, pp. 249–250.
