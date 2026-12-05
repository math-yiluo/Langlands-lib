# Complex Lie coordinates of a rational action

For a complex abelian scheme with a rational action of `A`, this module
compares the Lie algebra of global sections over the complex point with the
complex Lie space of the normalized exponential system.

- `fieldLieComplexLieEquiv` identifies the global Lie sections over `Spec ℂ`,
  with complex scalars acting through the global-sections isomorphism, with the
  complex Lie space of the exponential system; the identity map is complex
  linear.
- `coordinates_rationalCoordinateDifferential`: in these coordinates the
  coordinate differential of a rational endomorphism is its rational Lie map on
  global sections, and `complexFieldLieAction_charpoly` transfers the
  characteristic polynomials.
- `harrisRationalLieDeterminantCondition_complex_iff`: at the complex test
  point, the normalized reflex determinant condition on a rational action
  (Kottwitz's determinant condition) says exactly that the coordinate
  differentials have the complex-conjugated Kottwitz characteristic
  polynomials.

The determinant condition is that of R. E. Kottwitz, *Points on Some Shimura
Varieties Over Finite Fields*, J. AMS 5 (1992), §5, pp. 389–390; the complex
conjugation comes from the normalization of the reflex embedding at the
distinguished place.
