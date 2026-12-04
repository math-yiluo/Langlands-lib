# Mean determinant exponent of a segment cosocle

The mean member exponent of \([a,b]_\rho\) with step \(s_0\) is
\(s_0(a+(b-a)/2)\). The mean exponent of the terminal segment starting
\(q\) positions later increases by \(q s_0/2\).

Suppose the base representation becomes unitary on the centre after a
determinant twist with exponent \(t\). If a central element projects to
the \(n\)-th power of a scalar matrix with scalar \(u\), the absolute
value of the original base scalar action is \(|u|^{-r_0nt}\). The
member at position \(i\) multiplies that norm by
\(|u|^{r_0n s_0(a+i)}\). On a central scalar power of the head the
determinant-power tensor multiplies these norms over all positions.
The prescribed character of the inducing tensor gives the head
character at the same element. Its norm is \(|u|\) to the power
\((\deg\Delta)n(\operatorname{mean}\Delta-t)\).

Taking \(u\) to be a uniformizer determines the head's real unitarizing
exponent, since its norm is positive and strictly below one. The exponent
is \(t-\operatorname{mean}\Delta\). The terminal block therefore has
positive mean exponent relative to the unitary normalization of the whole
segment, giving the strict ray inequality for the ordered cosocle Jacquet
formula in Kaplan, Lapid and Zou, Proposition 7.2 (printed p. 1082),
when the step \(s_0\) is positive.

In Lean: `KPSegment.averageExponent` is the mean exponent, with
`KPSegment.sum_memberExponent_sub` and
`KPSegment.averageExponent_terminal_sub` for the sum and the terminal
shift. `exists_scalar_norm_of_unitary_realPowerTwist` gives the base scalar
norm. `IsKPSegmentHead.norm_centralCharacter_eq_rpow` gives the norm of the
head character, using the tensor norm theorem
`IsGenuineMetaplecticTensorProduct.scalar_norm_of_blockScalarPower`.
`IsKPSegmentHead.unitary_twist_exponent_eq` identifies the unitarizing
exponent. `determinant_kpLeviPrefixUniformizerPower_ofPair` computes the
determinant of the first-block ray, and `terminalBlock_norm_lt_one` and
`strictLocalSpectrum_twist_terminalSplitTensor` give the strict inequality
for the ordered tensor of the terminal and initial heads. Three general
statements are used: `twist_scalar_action` (a twist multiplies a scalar
action by the character value), its specialization
`kpRealPowerTwist_scalar_action`, and
`norm_mul_centralCharacter_of_unitary_twist` (unitarity of a twisted
central character).
