# The signed ordinary row in the comparison of packets

`KostantComparisonStatement` gives a local criterion for `Comparison` in
the proper factor argument of AGIKMS, *Local Intertwining Relations and
Co-tempered A-packets of Classical Groups*, Appendix D.3, pp. 184–185.
This is a derived conditional result. The individual geometric and
analytic data enter through `KostantInputs`.

Fix a classical packet \(X\), a Whittaker datum \(w'\) on its group and
an ordered factorization \(D\) over a nonarchimedean local field of
characteristic zero. Use coordinates for \(w'\) and the two reference
data on the factors. Assume uniqueness up to scalars for Whittaker
functionals for each source member at \(w'\) and each factor member at
all its data. This permits the zero space of functionals.

The local inputs include nonarchimedean group structures and right
invariance of Haar measures, character germ models for the three packets
for a common additive character, a tensor expansion for the factors,
continuous actions commuting with scalars, and three families of orbit
rows on a common index set. The following conditions are imposed.

* The invariant zero fibres have finite orbit decompositions with quotient
  measures as in `OrbitFiber`. Supply Whittaker lattices at a distinguished
  regular source orbit and at every regular factor orbit for the specified
  factor data.
* Identify the two quadratic forms on the source and tensor models with
  the forms of two Lie kernels by additive homeomorphisms. Give Weil data
  satisfying `Kottwitz` and an ordinary row with a chosen source index.
  Its factor must equal `normalizedNilpotentFactor` at one and the source
  slice coefficient at the distinguished orbit. The regular slices of the
  two factor rows have unit coefficients.
* Require finite interpolation of source coset volumes by products of
  factor volumes. For each row and finite collections of cosets, require
  simultaneous interpolation of the source Gauss values multiplied by
  \(\gamma(P_0)/\gamma(P_1)\) and the products of factor Gauss values.
  This uses the full distinguished coefficient, allowing either splitting
  sign.
* The two factor codimensions add to the source codimension. Assume
  `FactorNeighborhoods` for the actual matching relation on the lifted
  tests, a contracting square dilation of radius less than one in norm,
  and simultaneous ray identities with the product scalar on the source.
  The three outer lifts obey both `TripleTransport` identities.

Then there exists a `Comparison` for the given packet, datum and
factorization. Its target uses the tensor germ model. No induction
hypothesis about the source pairing is included.
