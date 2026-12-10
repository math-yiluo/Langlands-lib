# Smooth parameter twists on finite central covers

For functions smooth along given one-parameter subgroups, the product rule
assigns each derivative in a word to either the scalar function or the
vector-valued function. `IsSmoothAlong.smul` sums these terms and uses the
ordinary derivative product rule. Uniqueness of each derivative identifies
this sum with the canonical right derivative in
`IsSmoothAlong.iteratedRightDerivative_smul`.

`RealReductiveGroup.isSmoothAlong_of_locally_comp_cover` takes the time-zero
derivatives of \(B(g\exp(tX))\) on the base for a local representative \(B\).
These derivatives are smooth by smoothness of the partial derivative of a
smooth family of curves. A lifted curve through a point stays near that point
for small time, and projects to the corresponding curve on the base. Local
agreement therefore persists under each right derivative. The global
pullback lemma `RealReductiveGroup.isSmoothAlong_comp_cover` uses the same
representative at every point.

For a minimal parabolic pair, `twistInducedSection` multiplies a section of
parameter \(\nu\) by \(\exp((\nu-\nu')(H(g)))\), where \(H\) is the lifted split
coordinate. The real-linear functional \(\nu-\nu'\) is smooth on the
finite-dimensional split Lie algebra, so the scalar multiplier is the
pullback of a smooth function. The split coordinate adds \(X\) under right
multiplication by \(m\tilde a_X n\). Its scalar exponential cancels the
change from \(\nu\) to \(\nu'\) in the covariance formula. The coordinate
vanishes on the lifted maximal compact. Twisting a section at zero thus
realizes the same compact vector at any parameter.

The construction uses the exponential-coordinate model of Wallach, *Real Reductive Groups I*,
§§2.1.6–2.1.8, and the normalization of Knapp,
*Representation Theory of Semisimple Groups*, Chapter VII, equation (7.2).
