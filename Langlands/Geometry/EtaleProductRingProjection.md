# Projection of étale cohomology to a coefficient factor

Let \(A=\prod_i R_i\) and \(B=R_j\), with the evaluation homomorphism
\(A\to B\). Projection of a small-étale sheaf of \(A\)-modules is scalar
extension along this homomorphism. The module comparison
`extendScalarsIsoCoextendScalars` identifies tensor extension with
coextension. Coextension on presheaves carries sheaves to sheaves, since
coextension of modules is a right adjoint. The adjunction with restriction
then descends through the fully faithful inclusions of sheaves into
presheaves. Uniqueness of left adjoints to restriction identifies this
coextension on sheaves with sheafified tensor extension.

The comparison `sectionsCoextendScalarsIso` uses evaluation at the terminal
object of the small étale site. Since coextension is computed on section
modules, it commutes with this evaluation. This also gives
`sectionsFactorProjectionIso` for tensor extension.

Coextension of modules and of sheaves is exact along the factor projection,
since each coextension is both a left and a right adjoint. Coextension
of sheaves preserves injectives, as it is right adjoint to exact
restriction. An injective resolution therefore projects to an injective
resolution. Applying the global section comparison to the resolution
and passing to homology gives `cohomologyFactorProjectionIso` in every
degree. Tensor extension along the factor projection preserves limits,
and `cohomologyFactorLimitIso` applies this to an inverse system of
cohomology modules. Its component at each stage is the cohomology
comparison for that stage.
