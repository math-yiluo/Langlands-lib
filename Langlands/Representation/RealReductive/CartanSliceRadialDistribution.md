# Radial expansion in a real Cartan's exponential coordinates

`cartanSliceRestrictForm` restricts a complex linear form on the chart
Cartan to the real Cartan by \(x\mapsto e(1\otimes x)\). The
exponential-chart Lie equivalence identifies the tangent adjoint action
with the ambient complexified adjoint action. A group element
centralizing the real Cartan therefore fixes its complexification in
the chart.

If the base point \(b\) centralizes the Cartan, its adjoint action
preserves each weight space. The sorted weight basis has a single
vector on each nonzero root line, and the zero-weight vectors belong
to the Cartan. This yields the scalars \(a_i\) at \(b\).
Exponentiation multiplies the scalar on a root line by
\(\exp(\alpha_i(x))\), where \(\alpha_i\) is the restricted weight.
At a regular point of the slice, the fixed Lie algebra equals the
Cartan. Passage to its complexification, using the real and imaginary
tensor components, excludes the eigenvalue \(1\) on any nonzero root
line there. These are the adjoint hypotheses of the chamber expansion.

`exists_sum_exp_of_cartanSliceDistribution` applies
`exists_sum_exp_of_cartanRadialDistribution` on the open preconnected
set of real slice coordinates. It takes an invariant distribution, a
continuous Haar representative on the regular locus, and central
eigenvalues at \(\nu-\rho\) with distinct Weyl translates of \(\nu\).
The result gives the adjoint scalars at \(b\) and a sum of exponentials
for the denominator times the representative on the chamber.

This specializes the radial-equation method of Harish-Chandra,
*Discrete series for semisimple Lie groups I* (1965), §12. The
adjoint calculations use the exponential formula on root spaces
and the fixed-space characterization via the Weyl discriminant.
