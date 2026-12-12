# Hecke-equivariant Matsushima occurrence on the Harris CM tower

`cmHarrisMatsushimaOccurrence` proves `CMHarrisMatsushimaOccurrenceStatement`
at both derived-category universes `wS` and `wR`. Under the division and rank
hypotheses, let \(\pi_f\) be admissible with a nonzero vector fixed by
\(K_U=(\operatorname{inverseOpposite} U.\mathrm{obj}).\mathrm{subgroup}\).
Suppose the cohomological automorphic embedding holds in degree \(r\) for
\(\pi_f\) and \(\rho\). For each \(\lambda\mid\ell\) satisfying the tower
fixed-vector comparison, the level Hecke multiplicity space
`cmHarrisLambdaTowerHeckeMultiplicity` in degree \(r\) is nontrivial.
The finite part and the coefficient representation may both be reducible.

## From finite coverings to natural comparison

The proof first establishes affine Riemann existence (`hRE`). A smooth affine
complex scheme admits a smooth proper compactification with strict normal
crossings boundary by `smoothAffineNormalCrossingsCompactification`. On the
complement, a finite topological covering gives an algebra of locally bounded
holomorphic functions extending across the boundary.
`normalCrossingsLocallyFreeBoundedFunctions` gives finite local freeness.
`locallyFreeBoundedFunctionsAlgebraization_of_properGAGA` applies
`properFiniteLocallyFreeGAGA` to algebraize this extension and recover the
covering over the complement.

The proof uses `hRE` twice. It supplies étale local trivializations for the
degree-zero and degree-one cohomology rows of elementary fibrations, and
it gives étale-local effacement in degree one for constant coefficients.
Together with `artinElementaryFibrationNeighborhood` and the vanishing of
the higher rows in `artinElementaryFibrationLocalSystemRows`, these give
effacement for constant coefficients by induction. Passing to finite locally
constant coefficients and applying `artinComparisonHigherDirectImage_of_effacement`
gives the higher direct image vanishing `hacyclic`.

## From the automorphic embedding to tower cohomology

The final application of
`cmHarrisMatsushimaOccurrence_of_uniformization_and_higherDirectImage`
uses `cmHarrisComplexUniformization` and `hacyclic`. The latter gives
`cmHarrisLambdaBettiNaturality_of_higherDirectImage`, which compares the
cohomologies compatibly with level transporters. This compatibility lets
the reduction transfer the fixed-vector comparison and the Hecke action.

In that reduction, invariant complements on the compact quotients split
the embedded summand of the automorphic forms. Pairing the archimedean
character with the inverse character in the coefficients and fixing a
nonzero relative cohomology class gives a nonzero Hecke map on the finite
fixed vectors. The diagonal into the product over the nonempty
uniformization index preserves this map's nonvanishing. The scalar changes
in `cmHarrisMiddleDegreeOccurs_of_automorphicComparison` then descend
nonvanishing from \(\mathbb C\) to \(K\) and extend it to \(K_\lambda\),
where the natural comparison identifies the desired tower occurrence.
