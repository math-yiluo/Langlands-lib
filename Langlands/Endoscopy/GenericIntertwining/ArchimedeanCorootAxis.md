# Scaling the spectral axis to the cocharacter

`scaledAxis` evaluates the spectral axis at the direction of a weight
and multiplies by the product of the field scale and the degree.
`scaledAxis_eq` gives the cocharacter formula for this vector.

Take a pinned path \(Z\) and simultaneous paths \(H\), a unit
\(e\in\mathbb R^\times\), any family of wall blocks and any compact
label \(i\). Write \(D\) for the grading of \(Z,H\) at \(e\).
Let \(x\) lie in the split centre of the initial Levi \(L\), with
restriction \(\beta\) in the support of the weight path. For
\(d=D.\mathrm{degree}(\beta)\) and
\(\delta=D.\mathrm{weights}.\mathrm{dir}(\beta)\),
`coroot_axis` identifies the axis in the split part at \(i\).
Multiplying it by \(ed\) gives the pullback under the split
isomorphism of the diagonal vector `Z.root.matrices.eval x`.
The real and complex normalizations use \(e=1\) and \(e=2\),
respectively.

To see this, apply the split isomorphism and test with arbitrary real
linear forms. For each complexified form, `PinnedPath.axis` converts
evaluation at the axis multiplied by \(d\) to the intrinsic shift.
`SplitMatrices.Spans.shift_eval` converts the shift multiplied by
\(e\) to evaluation at \(x\). The real dual separates vectors.

`signed_direction` starts with the restriction of \(\alpha\) in the
initial positive set. For either orientation of its direction, it
gives \(x=\alpha\) or \(x=-\alpha\) with that direction, restriction
in the support and unchanged degree. This uses stability of the
support under negation, oddness of the direction map there and the
absolute value in the level degree.
