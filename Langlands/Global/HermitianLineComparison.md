# Comparing Hermitian line masses by two orbit rectangles

`HasFrameLineScale` records two choices of rectangles for the unitary group
of a Hermitian line of coefficient $a$ extended by a hyperbolic plane.
Both use one Haar measure on the group and one normalized family of fiber
measures. The stabilizer of the vector of value $a$ is presented using a
fixed reference coefficient $t$. The product of stabilizer and orbit masses
divided by the ambient rectangle mass is $s$ at level $a$ and $sr$ at zero.
The existence of rectangles with prescribed relative factor $r$ is a hypothesis.

Suppose the algebra is a division algebra with involution of the second kind.
Write $M$ for the ambient rational domain mass, $v$ for the reference plane
covolume, $L$ for the line domain mass and $P,S$ for the masses of additive
transversals for the two translation coordinates. By applying
`HasOrbitRectangleScale.mass_eq` to `null_rectangle_ratio` and
`plane_rectangle_ratio` we get

$$L(PS)=M(sr),\qquad v=Ms.$$

Thus `HasFrameLineScale.mass_eq` gives $L(PS)=vr$ by associativity.
`HasFrameLineScale.line_mass_eq` uses the same reference plane measure and
the same two additive measures for two coefficients. It chooses common
transversals by `exists_frameShiftTransversal` and `exists_frameSkewTransversal`.
Since $PS$ is finite and nonzero, equal relative factors imply equal line
masses. This argument derives the comparison directly from the two orbit
identities without prescribing the individual ambient masses.
