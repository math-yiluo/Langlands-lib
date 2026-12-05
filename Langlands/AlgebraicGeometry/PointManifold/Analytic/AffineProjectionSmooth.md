# Affine smoothness from a finite projection

`exists_isStandardSmoothOfRelativeDimension_away_of_projection` supplies the finite projection
argument used in `reducedSubmanifoldSmooth`. It compares polynomial vanishing with the
derivatives of the local parametrization.

The ambient complex algebra is standard smooth and has a chosen finite system of algebra generators. Their evaluations on a family of complex points form a local analytic parametrization into a closed set with finite projection data. The projection composed with the parametrization has a bijective differential at the point. The ideal defining the affine quotient vanishes along the family near the point and contains the images of every polynomial that vanishes on the closed set.

A point derivation annihilating the ideal pulls back to a derivation on the polynomial algebra. The pullback agrees on the variables with the directional derivative of polynomial evaluation, so the two agree on every polynomial. Its vector of values on the generators therefore annihilates all polynomial differentials of the closed set. `FiniteProjectionData.mem_range_fderiv_of_forall_fderiv_eq_zero` places this vector in the image of the parametrization's differential. Agreement on the algebra generators then identifies the original derivation with the derivative of the point family in that direction.

The projection polynomials give the independent regular functions required by `exists_isStandardSmoothOfRelativeDimension_away_vanishing`. The resulting quotient is standard smooth of relative dimension equal to the parameter dimension after inverting one element nonzero at the point.
