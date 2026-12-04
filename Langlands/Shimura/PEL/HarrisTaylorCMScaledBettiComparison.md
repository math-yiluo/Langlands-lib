# Descent of the Betti comparison from scaled levels

`cmScaledPresheaf` reindexes a linear presheaf \(B\) on the scaled level
category. An arrow \(X\to Y\) with underlying transporter \(b\) has map
\(\ell^{s_Y-s_X} B(b)\). The exponent differences add, which makes these
maps functorial.

Consider a comparison from scaled cohomology to this scaled presheaf.
The identifications of scaled cohomology at one level transport the
comparison to a family of maps from the same unscaled module. The
identity transporter from exponent zero to exponent \(s\) acts by
\(\ell^s\) on both sides. Naturality and invertibility of \(\ell\) in
the coefficient field therefore identify the maps at exponent \(s\)
and at zero. For an arbitrary transporter, naturality at the least
admissible exponent may now be divided by the corresponding power of
\(\ell\). `cmScaledDescentIsoOfScaledNaturality` uses this calculation to
produce the natural isomorphism of unscaled presheaves.

`cmHarrisLambdaBettiComparisonIsoOfScaled` applies the argument to the
Harris tower with the Galois action forgotten. It uses the actual
identifications of scaled \(\lambda\)-adic cohomology and the scalar
extension of the componentwise Betti presheaf. The input compares
these presheaves on scaled arrows. The scaled coefficient maps use
`cmHarrisLatticeTransport` to multiply the adelic coefficient action by
\(\ell^{s_Y-s_X}\), carrying the lattice at the level of \(Y\) into the
lattice at the level of \(X\). For the construction of the lisse sheaves
from invariant lattices and their maps under adelic transport, see
Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties*, III.2, printed pp. 94–96.
