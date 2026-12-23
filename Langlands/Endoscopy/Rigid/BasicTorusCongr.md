# Mapping basic torus classes

`mapBasicTorus_eq_of_eq` shows that the map on representatives in
`BasicTorusMap` respects the quotient defining `BasicH1` for a commutative
group scheme with identity central inclusion. This supplies independence of
the representative when applying the naturality condition in
`IsKottwitzTorusFamily`.

If two representatives have the same class, `Quotient.exact` gives a point
$a$ with $z'(w)=a^{-1}z(w)\sigma(a)$ for $\sigma$ the projection of $w$.
Apply the homomorphism on geometric points induced by $f$.
`affinePointsTarget_smul` identifies $f(\sigma(a))$ with $\sigma(f(a))$.
Thus $f(a)$ witnesses the same relation between the two images, and
`Quotient.sound` gives equality of their classes.
