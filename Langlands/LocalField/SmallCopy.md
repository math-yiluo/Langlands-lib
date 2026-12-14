# Copies of local fields in a specified universe

`LocalField.Copy` identifies a nonarchimedean local field in a chosen universe with a given topological field by a homeomorphic ring isomorphism. If the original field is itself a nonarchimedean local field, `Copy.valuation_eq` follows from the normalized valuation transport in `RingEquivTransport`.

`Copy.ofRingEquiv` uses the pulled-back valuation and `WithVal`. As in the transport argument of `Shimura.Unitary.LocalHermitianWitt`, the valuation comparisons are preserved in both directions. The neighbourhood bases defined by valuation balls give continuity of the equivalence and its inverse. Local compactness transfers by the homeomorphism, and surjectivity provides a witness to nontriviality. `Copy.small` applies this construction to the ring equivalence from `Shrink`, allowing group schemes and their point groups to be formed in a common universe.
