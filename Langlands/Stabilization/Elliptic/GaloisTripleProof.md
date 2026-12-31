# Elliptic data and quasi-split endoscopic triples

`galoisEllipticTriple` proves `GaloisEllipticTripleStatement` in the matrix
coordinates of `GaloisTriple`. The source is R. E. Kottwitz, *Stable trace
formula: cuspidal tempered terms* (1984), §§7.1–7.6, pp. 629–631.

The proof supplies six results to `galoisEllipticTriple_of_structure` in
`GaloisTripleReduction`.

* `UntwistedOutFiniteProof.untwistedOutFinite` gives finiteness through the
  identification of the outer group with that of the auxiliary untwisted datum.
* `Coefficient.SemisimpleCentralizerProof.semisimpleCentralizer` gives the
  algebraicity and reductivity of the dual group of the datum. The continuous
  homomorphism from `outerActionLift` gives a matrix L-group with this dual
  group and the prescribed outer action. `quasiSplitRealization` realizes it
  over the number field, producing a triple over each datum.
* For existing triples, `GaloisTripleComparison` transports a dual model to
  the conjugate of the target L-group. `dualIsomorphismRealization` then gives
  a rational isomorphism realizing the specified dual isomorphism.
  `innerRealizationDual` identifies inner equivalence over the algebraic
  closure with membership of the quotient of two dual isomorphisms in the
  target datum's `outKernel`.
