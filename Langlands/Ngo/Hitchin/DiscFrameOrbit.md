# The orbit on the complement of the discs

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, p. 84,
uses the regular semisimple locus to relate the global action and the
disc modifications. This module constructs the orbit for the gluing
functors under two explicit conditions on the complement. It works on
the curve family over an affine test, with the hypotheses of the gluing
equivalences. In particular the base field is perfect, the curve is
smooth of relative dimension one and separated, the marks are closed
and equipped with coordinates, the groups are affine flat and locally
finitely presented, and the invariant morphism is affine.

Fix the parameter, a reference pair $P$ in its fibre, and a stabilizer
evaluation. Assume `RegularOver` for $P$ on the complement, and assume
that each open pair has locally a field in common with the restriction
of $P$ (`LocallyRelated`). The open pair groupoid here uses the scheme
of fields of the prescribed characteristic.

`DiscProduct.restrictPair_eq` and `restrictTorsor_eq` identify the open
parts of the patching functors with direct pullback. In particular the
unit torsor restricts to a torsor pointed by the group identity. The
relative frame classification applied to `HiggsFiber.naturalTranslation`
now gives `regularPairOrbit`. Its orbit functor is essentially surjective
by the same classification. Thus `productMap_essSurj_of_regular` follows
from the open orbit test if restriction of centralizer torsors is
essentially surjective. The extension assumption is separate from
regularity. The construction concerns the product map before passing
to the diagonal quotient.
