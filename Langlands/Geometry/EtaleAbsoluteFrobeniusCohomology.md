# Absolute Frobenius on small étale cohomology

Let \(X\) be a scheme of characteristic \(p\), with \(p\) prime, and let
\(f\) be the \(m\)-fold absolute Frobenius. For coefficient modules in the
scheme universe, `inverseImageFrobeniusIso` identifies the small étale inverse
image along \(f\) with the identity. Its direct image counterpart comes from
`AlgebraicGeometry.Etale.overPullbackIterateFrobeniusIso` in
`WeilConjectures.SixFunctors.Etale.UpperLowerStar.AbsoluteFrobenius`, which
uses the relative Frobenius isomorphism of every étale test scheme.
The inverse image comparison is the adjoint mate of that identification.

`sectionsPullbackWithCoefficients_frobenius` applies the mate formula for the
adjunction unit and compares the maps to the terminal pullback on the site.
This gives the identity on sections with precisely the coefficient morphism
supplied by `inverseImageFrobeniusIso`.

The comparison is then applied degreewise to bounded-below complexes and
localized at quasi-isomorphisms. The right-derived normalization of geometric
pullback reduces its equality with the identity to the degreewise result.
Compatibility with the degree-zero singleton functor gives
`sheafDerivedPullbackWithCoefficients_frobenius`. Applying homology gives
`cohomologyPullbackWithCoefficients_frobenius` in every nonnegative degree.
