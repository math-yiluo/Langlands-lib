# Naturality of the λ-adic and Betti comparison on the Harris CM tower

For a complex uniformization of the Harris CM tower with index \(I\),
`cmHarrisBettiComponentLevelCohomology` is the presheaf giving the
product of \(I\) copies of the given Betti cohomology in each degree.
Each transporter acts componentwise by `cmHarrisBettiPullback`.
The uniformization uses the identity on the discrete index in its
compatibility with the tower maps.

`CMHarrisLambdaBettiNaturalityStatement` concerns a division algebra
and quantifies over the complex uniformization, the prime \(\ell\),
the derived-category instances, the place \(\lambda\mid\ell\) and
the degree \(i\). It asks for a natural isomorphism of presheaves of
\(K_\lambda\)-modules between the underlying presheaf of
`cmHarrisLambdaLevelCohomology` and
`cmHarrisBettiComponentLevelCohomology` extended from \(K\) to \(K_\lambda\).
In particular, for each transporter \(V\to U\), the component
isomorphisms at \(U,V\) must commute with the corresponding
contravariant cohomology maps. On the λ-adic side those maps are
the normalized maps of `cmScaledDescentMap`.

The classical comparison uses the map from the complex analytic
site to the small étale site at torsion coefficients, followed by
the inverse limit and the scalar extension to \(K_\lambda\).
The naturality required here is the tower form of this construction.
It uses the uniformization and compatible finite-adelic translations
of Harris and Taylor, *The Geometry and Cohomology of Some Simple
Shimura Varieties*, III.1–2, printed pp. 91–92 and 103–104. For the
site comparison and the limit construction, see Milne, *Étale
Cohomology*, III.3.12 and III.3.15, printed pp. 117–118, and V.1,
printed pp. 163–164. Matching the integral coefficient maps under
transport and the powers of \(\ell\) in the two constructions is a
requirement of naturality.

`cmHarrisLambdaBettiComparison_of_naturality` evaluates the natural
isomorphism at a level to give the fixed-level proposition
`CMHarrisLambdaBettiComparisonStatement`. It identifies the functor's
scalar extension along `algebraMap` with the tensor product using
the given algebra structure of \(K_\lambda\).
