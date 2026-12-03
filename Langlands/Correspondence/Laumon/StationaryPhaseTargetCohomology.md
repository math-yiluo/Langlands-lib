# Concentration of the target nearby stalk at Fourier infinity

Let \(k\) be a finite field, \(\ell\) a prime different from its characteristic, and
\(\psi\) a nontrivial additive character with values in \(\overline{\mathbf Q}_{\ell}\).
For a bounded constructible complex on the affine line with perverse Weil realization,
`isZero_infiniteFourierTargetStalkCohomology` proves that the coefficient complex of the
target nearby stalk at \(\infty'\) has cohomology only in degree \(-1\). This gives the
target concentration used in the proof of Laumon (1987), Proposition (2.3.3.1)(ii), p. 161.

`infiniteFourierTargetStalkConcentration` proves the quantified statement
`InfiniteFourierTargetStalkConcentrationStatement`.

`infiniteFourierTargetStalkGenericSectionsIso` uses the nearby-stalk comparison on the
identity chart and the factorization of the strict chart map through the strict target
trait. The geometric generic fibre lies in the affine target, where the compactified
transform restricts to the arithmetic Fourier transform (`infiniteFourierGenericRestrictionIso`).
The latter has geometric generic cohomology concentrated in degree \(-1\) by
`isZero_homology_infiniteFourierGenericPullback`. Coefficient sections on the separably
closed generic point commute with cohomology.
