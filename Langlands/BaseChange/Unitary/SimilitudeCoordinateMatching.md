# Regular stable matching under changes of coordinates

`SimilitudeDatumEquiv.matching` descends `RegularStableMatching` from a pair of pulled-back test functions along an isomorphism of unramified similitude data. The fields and the model coordinates may live in different universes. This is a formal change of variables for the regular orbital comparison, in the local base change setting of Kottwitz (1986, §4, pp. 249–250) and the similitude setting of Clozel (1990, §6.1, pp. 282–285).

Given a regular element, write it as the image of an element in the source model. The equivalences `ordinary` and `twisted` carry its stable class and norm fibre back to the source. They preserve normalized Haar measure and intertwine the twists. `reference` restricts the inverse coordinate map to the centralizer of the chosen element.

For arbitrary representatives, measures and conjugators on the target, transport the reference measure by `reference` and pull back the conjugators by the ambient matrix isomorphisms. The two centralizer transport squares commute. On the ordinary side this follows by applying the faithful matrix representation and commuting the change of coefficients with conjugation. On the twisted side one also commutes it with scalar extension. Consequently both transported families of quotient measures use the prescribed centralizer normalization. The equality of stable sums now follows from matching in the source and `OrbitalCoordinateEquiv.sum` on each side.

Existence of representatives and compatible measures and integrability of orbit functions follow directly from the regular class, orbital measure and integrability results for the target datum.
