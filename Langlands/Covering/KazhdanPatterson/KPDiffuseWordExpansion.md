# Removing a continuous contribution at one good place

Fix the exceptional set $V$, rank $r+1$ and a finite place $w$ outside $V$. The words here use the standard Hecke scalars and their complex conjugates, with independent choices at every letter. This module applies the abstract separation proved in `KPMixedWordMoments` to the block comparison.

* `KPAtomicWordExpansion V r F` expresses the value of $F$ on each word by an unconditionally convergent series. Each term is a coefficient times the word evaluated on a system of Satake parameters. For each standard scalar the values on the support of the coefficients have a common bound. No condition of isobaricity is imposed.
* `KPDiffuseWordExpansion V r w F` gives an integral expression with a complex density, absolutely integrable for each word. The standard scalars at $w$ are essentially bounded, and for every fixed Satake parameter at $w$ the corresponding fibre meets the nonzero locus of the density in a null set.

`KPAtomicWordExpansion.eq_zero` proves that a word function admitting both expansions vanishes. First discard the terms with zero discrete coefficient. Use the finite set of unconjugated standard letters at $w$ in `KPMixedWordMoments.hasSum_zero`, with bounds given by the maxima of the discrete and integral bounds. The conjugate letters already occur in the alphabet. Agreement on the selected letters would imply agreement of the local Satake parameters by `eq_of_standardHeckeScalar_eq`, so the null set hypothesis suffices.

The discrete class is closed under subtraction and scalar multiplication. Both `CoverWordSpectrum` and `KPBlockWordExpansion` give discrete expansions by forgetting restrictions on the supported parameters. Hence `KPBlockWordExpansion.of_diffuse` removes a diffuse remainder from a comparison of an atomic word function with a block expansion. Establishing the initial comparison and the required bounds and null sets is external to this argument.
