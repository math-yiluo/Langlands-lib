# Exponential charts of the norm-one group

The norm-one group is a closed subgroup of the units of the ambient matrix tuples, so the
Library's closed-subgroup exponential structure `isExpLieAlgebra_of_isClosed` supplies a
neighbourhood of the identity on which the matrix logarithm inverts the exponential and maps
group points into the real Lie model. For a point \(x\) of the group, the chart domain
`harrisUnitaryChartDomain x` is the open set of ambient tuples \(a\) with \(ax^{-1}\) in this
neighbourhood, and the chart `harrisUnitaryLogAt x` sends \(a\) to the projection onto the Lie
model of \(\log(ax^{-1})\). The chart is smooth on its domain, vanishes at \(x\), and inverts
\(Y\mapsto\exp(Y)x\) on group points of the domain (`harrisUnitaryExp_logAt_mul`): for such
points the logarithm already lies in the model, so the projection does not change it.
The matrices of \(\exp(Y)x\) depend smoothly on \(Y\)
(`contDiff_harrisUnitaryMatrix_exp_mul`).

`contDiffOn_comp_of_contDiffAt_exp` is the smoothness criterion used for functions on the
group. Let \(f\) be a function on the group such that \(Y\mapsto f(\exp(Y)x)\) is smooth at
\(0\) for every \(x\), the test used by the Library's smooth quotient
`harrisUnitarySmoothQuotient`. If \(\gamma\) is a family of group points whose matrices depend
smoothly on a parameter in an open set, then \(f\circ\gamma\) is smooth. Near a parameter
\(p\) with \(x=\gamma(p)\), the function \(f\circ\gamma\) agrees with the composite of the
smooth map \(a\mapsto f(\exp(\log_x a)\,x)\) and the matrices of \(\gamma\), because the chart
inverts the exponential on group points near \(x\).

The auxiliary abbreviation `NormedEnd` makes the right multiplication maps use the operator-norm
topology on continuous linear endomorphisms.

The exponential notation follows Borel–Wallach, *Continuous Cohomology, Discrete Subgroups,
and Representations of Reductive Groups*, second edition, 0.1.5, printed p. 2. Their VII.1.6,
printed p. 139, identifies a Lie algebra element \(x\) with the derivative along the right
translations \(t\mapsto g\,e^{tx}\). The curve \(t\mapsto\exp(tY)\,g\) equals
\(t\mapsto g\exp(t\operatorname{Ad}(g^{-1})Y)\), so it is such a curve. The chart and its
smoothness criterion are not taken from those passages. They come from the Library's
closed-subgroup exponential structure `isExpLieAlgebra_of_isClosed` and the composition
argument above.
