# Local restriction and descent on centers

The lemmas in `Langlands.GroupScheme.LocalGroupIso` isolate the group-theoretic descent needed in `InnerCentralizerCenterStatement`.

## Restriction

Suppose a local group isomorphism on a cover preserves two represented subgroup functors. At each cover point, restrict the equivalence of ambient points to the two subgroups. Transport this equivalence to the points of the representatives using `SubgroupFunctor.IsRepresentedBy.pointsEquiv`. The resulting maps commute with the inclusions by construction. Postcomposition with the target inclusion detects equality, so naturality follows from that of the ambient isomorphism. This proves `exists_restriction`.

`preserves_torusCentralizer` applies the commutation criterion after every refinement of a test scheme. The local map carries the two given homomorphisms to one another. It preserves commutation by multiplicativity and reflects it by injectivity. In `preserves_center` one also uses surjectivity to test commutation with arbitrary points of the target.

## Descent

In `exists_center_iso`, suppose the changes of the local isomorphism along Galois automorphisms are given by inner automorphisms on the source. Restrict the local isomorphism to the represented centers. Every source center point commutes with each conjugating element pulled back to its test scheme. Thus the restricted maps, after postcomposition with the target inclusion, agree at a cover point and at each Galois translate. The inclusion is monic, so they agree on the representatives as well.

`LocalGroupIso.isIndependent_of_galois` promotes this equality over a finite Galois cover to independence of the cover point. Apply `LocalGroupIso.descend` using the faithfully flat quasi-compact field cover. Finally `LocalGroupHom.comp_value` at the identity of the test scheme recovers the given local map at every cover point, as required for the compatibility square.
