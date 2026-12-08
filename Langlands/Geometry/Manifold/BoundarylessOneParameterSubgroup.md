# One-parameter subgroups in a boundaryless model

For a Hausdorff real Lie group in a boundaryless model with complete model space, every
Lie algebra vector \(v\) gives a one-parameter subgroup \(\gamma\). The theorem
`Langlands.Geometry.Manifold.exists_oneParameterSubgroup_isMIntegralCurve` gives
\(\gamma(0)=1\), \(\gamma(s+t)=\gamma(s)\gamma(t)\), the integral-curve condition for the
left-invariant field of \(v\), and derivative \(v\) at zero in the extended chart at the
identity. The definition `boundarylessOneParameterSubgroup` bundles the resulting curve
as a homomorphism from `Multiplicative ℝ`. The integral-curve and derivative theorems
apply to this bundled choice.

This generalizes the integral-curve construction in
`Langlands.Geometry.Manifold.OneParameterSubgroupExistence` from the self model to a
boundaryless model with corners. Applying the tangent map of multiplication at \((g,1)\)
to \((0,v)\) gives the smooth left-invariant field. Mathlib's integral-curve existence
theorem gives a local curve through the identity. Left translation carries this curve to
any initial point with the same time interval. The uniform-time extension theorem then
gives a global curve. For fixed \(s\), the curves \(t\mapsto\gamma(t+s)\) and
\(t\mapsto\gamma(s)\gamma(t)\) solve the same equation and agree at zero. Uniqueness gives
the group law. At the identity, the tangent coordinate change is the identity and the
left-invariant field takes the value \(v\), giving the asserted chart derivative.
