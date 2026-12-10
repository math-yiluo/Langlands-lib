# Étale descent of integral Harris isomorphisms at small tame level

`WithAwayLevel.Iso.descend` descends a small-level isomorphism along a
surjective étale map. The two isomorphisms on each connected overlap
test coincide by small-level uniqueness under the canonical pullback
comparisons. Étale descent for prime-local homomorphisms therefore
applies to the forward and inverse maps.

The inverse, order and polarization identities can be checked after
the cover. The polarization identity also uses the canonical dual
comparison. Lifting each geometric point to the cover tests the level
orbit via the Tate comparison.

`WithAwayLevel.classTowerPullback_app_injective_of_finiteEtale` applies
this descent to equality of isomorphism classes. Over each connected
component of the base, choose a source component meeting the fibre
over one point. The restricted map is finite étale, so its image is
open and closed. It therefore covers the entire base component.
