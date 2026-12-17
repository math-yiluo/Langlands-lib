# Spherical multiplicities for the restricted section test

`KPTracePlace.sectionMultiplicity_spec` proves `SectionMultiplicityStatement`. Let the trace place have normalized integral splitting, with $n$ coprime to the residue characteristic and of normalized absolute value one. Use a topological field isomorphism from a $p$-adic model of the local field. The determinant quotient has order $n^2$ by `kpLocalUnitPowerIndex` and the primitive root hypothesis.

There is a choice of uniformizer and a uniform bound for the cardinalities of `sectionExponents` over all genuine terms. For each spherical ordinary automorphic object in the field model there is a tuple $z$ in its spectrum with nonincreasing norms. Apply `kpCellProjection`, which divides the multiplicity of $z$ by its Weyl stabilizer order.

* For the ordinary cell exponents of any equivalent transported model the result is one.
* For the covering multiset of `KPTraceSectionExpansion` the result is `sectionMultiplicity`, the number of determinant twists whose `kpSectionSpectrum` is the given spectrum.

## Proof

The uniformizer comes from `exists_kpStandardGenerators`. Each twist is genuine, admissible and irreducible. The bound `card_kpSectionCellExponents_le` for one twist uses the dimension of the lifted upper Iwahori invariants. `cover_uniformAdmissibility` controls this dimension independently of the term and the twist. Summing gives the bound for the entire multiset.

Use `sphericalSpectrumExistence` and order a tuple for the resulting spectrum by decreasing norm. The ordinary calculation is `kpCellProjection_linear`. On the cover, `kpSectionCellCount_eq` gives either the Weyl stabilizer order or zero for each twist. Summing counts and dividing by the nonzero stabilizer order gives the stated integer, including repeated occurrences of isomorphic twists.
