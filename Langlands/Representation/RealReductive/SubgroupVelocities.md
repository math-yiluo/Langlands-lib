# Analytic curves in an abstract subgroup

For a linear real reductive group `R` and any subgroup `H`,
`R.subgroupVelocities H` consists of the Lie algebra vectors realized as
initial velocities of curves through the identity in `H`. The curve must
be analytic near zero after applying the ambient realization. Products of
curves add velocities and reparametrization by a real scalar multiplies
them. This gives a submodule even when `H` has no given Lie structure.

For the commutator subgroup the curves
\(t\mapsto g\exp(tY)g^{-1}\exp(-tY)\) realize \(\operatorname{Ad}(g)Y-Y\).
Set \(g=\exp(sX)\), divide the velocity by \(s\), and let \(s\) tend to zero.
The velocity subspace is closed by finite dimensionality, so it contains
\([X,Y]\). Taking spans proves `derived_le_subgroupVelocities_commutator`.

If all velocities are realized, choose curves for a basis and multiply
them with each curve evaluated at the corresponding coordinate. Induction
on the finite index set gives an analytic map into the ambient algebra
with differential equal to the Lie algebra inclusion. The identity chart
is the projected local logarithm, so the composite has differential the
identity. The analytic inverse function theorem in `ProductChartInverse`
then puts a neighbourhood of the identity inside `H`. Translation gives
`isOpen_of_subgroupVelocities`.

This is an internal criterion for proving the product decomposition used
in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), II.5.1 and
proof of II.5.4, printed pp. 40–41. It allows one to prove openness of the
product without first assuming closedness of the derived subgroup.
