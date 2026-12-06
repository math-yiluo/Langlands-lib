# Relative cochains on the Harris CM norm-one slices

The fixed-level rational smooth functions tensored with the complex
coefficient representation carry diagonal actions of the Harris
stabilizer and the complex Lie algebra. The tensor of the scalar slice
restriction with the identity intertwines both actions after restriction
to the norm-one pair. Thus restriction on arguments and values takes
relative cochains to norm-one relative cochains with coefficients in
smooth functions on the real group. The two intertwinings and the Lie
homomorphism property give compatibility with the
Chevalley–Eilenberg differential.

The form in real frame \(t\) at finite point \(g\) is the
`harrisCochainForm` of the restricted cochain, followed by the coefficient
action at \(t\). Evaluating the form in the tangent frame at \(h\cdot o\)
gives the cochain's twisted tensor evaluation at \((t j(h),g)\).
The formula follows from the norm-one tangent-frame identity in
`HarrisUnitaryFormInverse` and the pure-tensor formula for twisted
evaluation. Exterior differentiation of the slice form agrees with the
relative differential by `extDeriv_harrisCochainForm` and the constancy
of the action at \(t\) on the slice.
