# Convergence and stable covariance over the real and complex fields

`orbitalIntegrals` proves `Archimedean.OrbitalStatement` for the raw integrals
of `Transfer.Archimedean`. The proof uses the full rational stabilizers in
both integrals, as in the conventions explained there for Shelstad,
*On geometric transfer in real twisted endoscopy*, §§1–2, pp. 1922–1925.

## Properness of the orbit map

The argument for openness in `SimultaneousTransfer.RationalClassOpen`
works on real and complex points. Localize the coordinate algebra of the
group at a nonzero element where the orbit map is smooth over its image
algebra. Smooth openness over a complete field gives a relatively open
piece in the geometric orbit. Density of rational points gives a point in
this piece, and translation gives openness of the rational orbit there
and at every other point.

For a semisimple element the closed geometric orbit over the algebraic
closure descends to a closed set of rational points using the closed map
from the integral base extension. Each rational orbit is closed in this
set because the other rational orbits are open in it. The properness
criterion for `cosetOrbit` now applies both to the full stabilizer and
to subgroups of finite index in it.

## Support and integration

If the source character is nontrivial on the stabilizer the prescribed
integrand is zero. Otherwise the weighted function descends continuously,
and its support is bounded by the preimage of the compact support of the
test. `orbitIntegrable` gives absolute convergence.

For an auxiliary test, take a compact bound on its projected support.
The orbit downstairs, parametrized modulo the rational points of the
neutral centralizer, has compact preimage of this bound. The projection
from the upstairs group onto this coset space is an open surjection.
Local compactness gives a compact set of lifts covering that preimage.
Two lifts of the same coset give the same upstairs conjugate by the
`fixes` property of `auxiliaryProjection`. Thus the orbit image of the
compact set of lifts bounds the support along the upstairs orbit. The
same integrability argument applies with trivial character.

## Change of representatives

If \(q=c\cdot\operatorname{conj}_x(p)\), coherent stabilizer measures
give a measure preserving map on cosets induced by \(y\mapsto x^{-1}y\),
by `conjugateMeasure`. At corresponding cosets the integrand for \(q\)
is the integrand for \(p\) multiplied by \(\chi(c)^{-1}\), by centrality
and the defining transformation law of the test. Integrate and use
`StableRepresentatives.sum_translate` to compare arbitrary transversals.
Taking the identity central element gives independence of representatives.
