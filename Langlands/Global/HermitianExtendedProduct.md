# Stabilizer masses from adelic products of plane measures

`adelicPlaneMeasure` sums the product of `realPlaneMeasure` and the
finite adelic measure $\nu_i$ at each rational level $i$, with coefficient
$\operatorname{ofReal}(m_i)$. The formula comes from `planeThetaMeasure_unfold`
when orbit integration factors over the real and finite places.
`planeBoxMeasure_adelicPlaneMeasure` evaluates the restriction to a measurable
finite adelic set $U$ followed by projection to the real space. Testing on a
measurable real set $S$ gives the measure of $S\times U$ term by term, so the
real coefficients acquire the factors $\nu_i(U)$.

Suppose the coefficients of the diagonal form are symmetric units over a
finite dimensional simple rational algebra in which every nonzero element
is a unit. Assume the stabilizers at **all** rational levels, including zero,
have finite covolume with respect to the given Haar measures, and the orbit
product identities hold with the indicated real and finite factors. Then
`planeThetaMeasure_eq_adelicPlaneMeasure` realizes the punctured theta measure
by this sum with weights the real values of the stabilizer covolumes. Finiteness
justifies converting these real values back to extended nonnegative reals.

`planeStabilizerMass_eq_of_phase` additionally assumes a nonempty diagonal
block, an involution of the second kind, Haar chart measures, orbital measures
finite on compact sets with the finite factors carried by their prescribed
levels, and a nonnegative constant $a$. If the constant-weight product sum
satisfies `IsPlanePhaseMeasure` and has temperate real projections on compact
finite subgroups, the stabilizer covolume at each $i$ with $\nu_i\ne0$ equals
$\operatorname{ofReal}(a)$. Indeed `planeVolume_finite_of_stabilizers` and
`planeThetaMeasure_growth` supply the corresponding finiteness and growth
for theta. The projection formula then gives both families of box identities
required by `IsPlanePhaseMeasure.mass_eq`.
