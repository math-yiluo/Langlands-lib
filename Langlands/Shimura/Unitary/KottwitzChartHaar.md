# Associated Haar measures in the common multiplier chart

The results `ordinary_transport` and `twisted_transport` describe the centralizer measures associated to a common tangent volume, in the coordinates used to restrict stable orbital identities. This derives the compatibility needed for the regular comparison of Kottwitz (1986, §4) and Clozel (1990, §6.1).

The inverse of the product isomorphism on units assembles any family of matrix conjugators into one ambient unit. The identity `conjugator_spec` recovers conjugation on the algebra by injectivity of the product map. The chart centralizer lifts give continuous group isomorphisms with the prescribed components. On the ordinary side the multiplier stays fixed. On the twisted side the matrix coordinate and the multiplier both undergo scalar extension before conjugation, by `extension_component` and injectivity of the upper diagonal on scalars. The ordered norm is fixed by the twisted adjoint action because the degree-th iterate of Frobenius is the identity.

These facts give ambient conjugators inducing the lifted maps. Applying `AmbientConjugator.map_measure` to the geometric basis and eventual box volumes in each associated measure proves the two pushforward identities for the given reference Haar measure.
