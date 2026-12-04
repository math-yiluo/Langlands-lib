# Casselman sufficiency on the finite cover

`kpCasselmanSufficiency` proves `KPCasselmanSufficiencyStatement`. The
argument is the sufficient direction of the Casselman criterion for finite
central extensions, Ban and Jantzen, Theorem 3.4 (printed p. 326), carried
out on the Cartan lattice of the covered general linear group.

Fix a unitary central character, a Borel Haar measure on the quotient by
the actual centre, and a smooth vector and smooth functional.

1. **Cartan cover.** `exists_kpCartanLattice_cover` gives a compact open
   subgroup, a finite set of residual diagonal lifts and the lattice
   `kpCartanLattice` covering the group modulo its centre. The nonnegative
   part of the lattice is used through the homomorphism from the natural
   lattice.
2. **Iwahori data.** `exists_kpBlockIwahoriContractions` gives one compact
   open subgroup inside any identity neighbourhood with Iwahori
   factorizations for every block shape. It also gives strict contraction
   at each maximal-cut ray (`kpLeviPrefixUniformizerPower_strictProjection`)
   and weak contraction by the whole nonnegative lattice for the Borel
   (`kpCartanLattice_dominant`).
3. **Volumes.** For each ray the double coset index is at most the squared
   norm of the inverse half modulus. The ray is central in its Levi.
   Conjugation by the ray maps the upper Iwahori piece into itself, and
   conjugation by its inverse maps the opposite piece into itself.
   `doubleCosetIndex_le_unipotent_contraction` bounds the index by the
   upper-radical index, which `norm_closedInverseHalfCharacter_sq`
   identifies with the squared norm of the inverse half modulus.
   `latticeCentralQuotientVolume`
   multiplies these into volume bounds for the cells on the actual
   quotient.
4. **Coefficient decay.** The hypothesis on the actual normalized Jacquet
   modules transfers to the localized action through
   `Jacquet.Localization.trivialEquiv` and `hasStrictLocalSpectrum_of_equiv`.
   It then transfers to the normalized compact compressions of the rays by
   `hasStrictLocalSpectrum_smul_compressedAction`.
   `exists_weighted_coefficient_bound_of_compression` turns these into
   geometric bounds on the lattice for a subgroup fixing both the vector
   and the functional. `compactTranslateLatticeBound` extends them to the
   compact translates in the Cartan cells.
5. **Integration.** `cartanLatticeSquareIntegrable_of_smooth` sums the
   squared coefficient bounds against the cell volumes and gives
   `IsSquareIntegrableModuloCenter` for the given measure.

The rank is positive by hypothesis, and the case of rank zero is excluded
at the start.
