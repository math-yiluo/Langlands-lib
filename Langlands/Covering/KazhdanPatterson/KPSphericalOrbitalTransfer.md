# Spherical orbital transfer for the tame Kazhdan–Patterson cover

`kpSphericalOrbitalTransfer` proves `KPSphericalOrbitalTransferStatement`, the all-torus identity of Flicker and Kazhdan, *Metaplectic correspondence*, Theorem 19. For the prescribed spherical transfer and a matrix with regular semisimple $n$th power, the ordinary and covered orbital integrals agree with their Weyl normalizations. The covering argument is the corrected star of the matrix. The centralizer need not be split.

## Reduction to one local pair

`kpSphericalOrbitalTransfer_of_traceReplacement` first reduces the assertion to compact Cartan tests. The normalized dominant functions span the ordinary spherical space. On each generator the transfer prescription identifies the covered coset function, and scalar translation reduces the central-character identity to the compact test identity in the relevant determinant class.

The local field is realized as a finite completion of a totally complex number field containing the required roots of unity. The chosen equivalence of covers respects the star map and the coefficient characters. At this distinguished place the family of local pairs consists of the compact Cartan tests and the pairs obtained from finite linear combinations of strict regular cells.

## Comparison and replacement

The ordinary adelic test is averaged along the split centre for use on the determinant norm-one group. The covering test is averaged for use on the quotient by the lifted split centre. Haar measures for the two operators are related by projection. Keep the auxiliary finite factors fixed and use the matching radial powers at the complex places. Power index $j$ means $j+1$ convolution factors.

For strict combinations, local matching at the distinguished place follows from `sectionFamily_match`. The other finite factors match by construction and the complex factors match on every split translate. Thus `KPSectionAuxiliaries.Assembled.compare` gives the comparison of operator traces by grouping the geometric expansions over power classes. Its multiplier is $n$ times `kpSectionSplitScale`, which accounts for the power map in the split parameter.

`sectionTraceReplacement` uses this comparison at indices $2k+1$ to obtain the Cartan comparison at index one. In the spectral calculation the auxiliary cuspidal pair and the even convolution powers give the operator moments on the two sides. The character moment comparison uses finite trace interpolation of the compact Cartan tests by strict combinations. The conclusion supplies compatible operator traces for the Cartan assembly with the convolution square at every complex place.

## Recovering local orbital integrals

For a rational matrix with regular elliptic power, the geometric argument makes an isolating cut at a spare finite place before applying replacement. Invariance under scalar roots on the linear side holds for the Cartan indicator and for the complex convolution powers. The isolated comparison and the nonvanishing calibration at the other places therefore give the local identity for one nonzero invariant measure. This is the power trace criterion in `KPSectionPowerCriterion`.

Weak approximation in the auxiliary window makes such rational points available arbitrarily near each local element with regular power. The local density argument, including uniqueness of invariant measures up to scale, gives the required identity for every regular right-invariant quotient measure. Transport back to the given local field finishes the compact Cartan step.
