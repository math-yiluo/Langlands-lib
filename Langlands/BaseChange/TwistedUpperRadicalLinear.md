# Linear coordinates for the two-block twisted radical fibre

`BlockShape.mem_unipotentSubgroup_iff_sub_one_mem` in
`Langlands.Group.GL.UnipotentEntries` identifies each element of the upper
unipotent radical with \(1+X\) for a strictly block upper matrix \(X\).
`BlockShape.upperBlocks_mul_eq_zero` gives \(XY=0\) for any two such matrices
in a two-block shape. Transposition takes these upper matrices to the
strictly block lower matrices used in `TwistedLocalDescent.ChartLinear`.
`twoBlockRadicalCoordinates` applies \(1+X\mapsto X^{\mathsf t}\) to give a
continuous group isomorphism from the radical to that additive group.

For a Levi element \(d\), the radical coordinate of \(u^{-1}d\sigma(u)\) is
\((d^{-1}ud)^{-1}\sigma(u)\). In the additive coordinates, the product of the
strictly upper terms vanishes, leaving the linear map
\(X\mapsto \sigma(X)-d^{-1}Xd\), expressed by
`twistedUpperRadicalOperator` and `twoBlockRadicalCoordinates_twistedRadicalFibre`.
This is the radical change of variables in Henniart–Lemaire, Mém. SMF 124
(2011), II.4.5, formula (1).

On the quotient of the full matrix space by the opposite parabolic Lie
algebra, each class has a unique strictly block upper representative. The
linear equivalence used in the proof takes the transpose of a strictly block
lower matrix and passes to this quotient. It intertwines the upper operator
with the operator induced on the quotient, so their determinants agree.
`twistedRelativeParabolicDiscriminant_eq_det_lower_mul_det_upper` combines
this comparison with the decomposition of the relative discriminant in
`TwistedLocalDescent.Duality`.
