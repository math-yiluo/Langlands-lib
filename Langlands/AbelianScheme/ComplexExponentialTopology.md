# Topological properties of the complex exponential

For an abelian scheme `A` over `Spec ℂ`, `ComplexPoints A` carries
`complexPointTopology A`.

- `complexPoints_isTopologicalAddGroup` proves continuity of the group
  operations by continuity of postcomposition
  (`continuous_rationalSchemePointMap`) and pairing
  (`continuous_rationalSchemePointPair`).
- `complexPoints_compactSpace` obtains compactness from properness using
  `localFieldProperPointProperties_proof` over the nondiscrete field `ℂ`.
- `complexPoints_surjective_nsmul` applies `algClosedPointDivisibility` to the
  identity test over `Spec ℂ`. Every positive natural number is nonzero in
  `ℂ`, and raising points to that power is repeated addition in `ComplexPoints A`.

The remaining lemmas concern an additive homomorphism from a normed additive
group `E` to a topologized abelian group `G`.

- `surjective_of_open_range_of_divisible` proves surjectivity of an open
  homomorphism to a compact topological group on which multiplication by every
  positive natural number is surjective. Its open image has finite index, and
  multiplication by the index kills the quotient.
- `continuous_isOpenMap_of_eventuallyEq` proves continuity and openness of a
  homomorphism to a topological group that agrees near zero with an open
  partial homeomorphism.
- `discreteTopology_ker_of_eventuallyEq` uses injectivity of the partial
  homeomorphism near zero to show that the kernel, as an integer submodule, is
  discrete.
- `isZLattice_ker_of_isQuotientMap` proves real spanning of the discrete kernel
  of a quotient homomorphism from a finite-dimensional real normed space to
  compact `G`. If the real span were proper, a nonzero real linear functional
  vanishing on the kernel would descend to a continuous surjection from `G`
  onto `ℝ`, contradicting compactness.

These steps are the topological part of the description of a complex abelian
variety as the quotient of its tangent space by the period lattice in
J. S. Milne, *Introduction to Shimura Varieties*, §6, printed p. 319
(PDF p. 331). Literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
