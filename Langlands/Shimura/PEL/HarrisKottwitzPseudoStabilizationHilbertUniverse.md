# Hilbert-space universes in the Harris trace comparison

The real group is small because the points inject into the product of a
finite-dimensional real algebra and the real multiplier line. Every
irreducible real Hilbert realization can therefore be transported
isometrically to a Hilbert space in `Type` by
`RealRepresentation.shrinkHilbert`. The finite-parts equivalence preserves
automorphic multiplicity by precomposition with its tensor product with the
identity of the finite representation. For the finite family, these
equivalences also preserve infinitesimal inequivalence.

`HarrisKottwitzPseudoStabilizationStatement.of_smallHilbert` applies the
comparison in Hilbert universe zero to the transported family. For the
vanishing and coverage hypotheses, it realizes an arbitrary small test
representation on `ULift` to apply the given hypotheses there. The real
intertwiners transfer the central character, the dual infinitesimal
character and the integrated traces. Composition of the compact-finite
equivalences transfers the covering match back to the small list. Thus the
comparison of Kottwitz (1992), proof of Lemma 4.2, is independent of the
Hilbert-space universe.
