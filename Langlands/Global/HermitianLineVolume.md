# Covolume for Hermitian line isometries

`frameLineDomain` chooses a Borel transversal in the product of the real
and finite adelic Hermitian line isometry groups for the left action of the
rational diagonal. Forgetting the unit and isometry proofs gives a continuous
injection of this diagonal into the discrete additive diagonal of
`HermitianNullTransversals`. This proves discreteness and allows the use of
`LeftCosetSpace.fundamentalDomain`. Its mass is nonzero for any Haar measure.

For a unit coefficient $a$, `compact_frameLineGroup` lifts a compact bound
on the value of a line isometry to a compact bound in the group. Indeed,
$\sigma(u)au=a$ implies $u^{-1}=a^{-1}\sigma(u)a$. This puts the pair of
value and inverse in a compact product. The map into that product of ambient
algebras, with the opposite algebra in the second factor, is a closed
embedding by `isClosed_frameLineGroup` and `Units.isClosedEmbedding_embedProduct`.
The same closed embeddings give local compactness in the adelic case.

`frameLineDomain_finite_of_reduction` uses `HasCompactLineReduction` on the
inverse of an arbitrary element. Inverting the resulting right translate
produces a left rational translate in a fixed compact set. The compact case
of `HasDyadicCover.finite_mass` proves finiteness. For a finite-dimensional
simple rational algebra in which every nonzero element is a unit,
`frameLineDomain_finite` invokes `hasCompactLineReduction` from
`HermitianLineReduction`. Then `HasFiniteDomainMass.rightInvariant` gives
right invariance of the Haar measure in `frameLine_rightInvariant`.
