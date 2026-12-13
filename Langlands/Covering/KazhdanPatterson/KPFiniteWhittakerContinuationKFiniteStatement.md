# The finite Whittaker coefficient on compact-finite sections

`KPFiniteWhittakerContinuationKFiniteStatement` formulates a variant of
Kazhdan and Patterson, *Metaplectic forms*, Corollary II.2.4, pp. 121–122.
It takes the cover, rational lift, complex splittings, additive character,
root characters and normalizations of `KPFiniteWhittakerContinuationStatement`.
The change of domain is motivated by using Eisenstein continuation on
vectors finite under the archimedean maximal compact subgroup.

`KPFiniteWhittakerContinuationKFiniteProperties` uses
`kpArchimedeanFiniteEisensteinSections` for agreement with the series in
the convergence range, pointwise meromorphy, tensor factorizations and
`IsKPExceptionalResidue`. By `mem_kpArchimedeanFiniteEisensteinSections`
this imposes `IsInfiniteSubgroupFinite` on the inducing section.
The maps `Eis` and `θ` still have ambient function spaces as their domains.

A family satisfying `IsKPComplexKFiniteFlatFamily` has fixed restriction to
$U(r)$, and each member lies in the corresponding principal series with
finite-dimensional span of its right $U(r)$-translates. The supplied linear
functionals $J_v$ must give meromorphic continuation on such families, with
agreement on the intersection of their regular domain and the open dominant
region. `IsKPComplexJacquetContinuation.kFinite` obtains this hypothesis by
restricting a continuation for all smooth flat families.

For each finite section $G$ extending to a tensor section for **every** tuple
of these compact-finite families, there is a meromorphic coefficient $Φ$ on
a dense open $V$ inside the given domain $U$ where both sets of shifted
completed root factors are analytic. For each such tuple and each corresponding
tensor section, on a dense open subset of $V$ the product of $Φ$ with the
normalized complex Jacquet values equals the full Eisenstein Whittaker
coefficient multiplied by the completed root factors at $1+n(ν_i-ν_j)$ and
one factor of $π$ per positive root per complex place.

In the closed chamber the coefficient extends holomorphically away from
points where a twisted root character equals the idele norm. At an exceptional
character its limit along $V$ at zero, after division by the finite root
product and multiplication by the original Jacquet integrals at the base,
is a positive constant times the Whittaker coefficient of the supplied
residue. The constant is independent of $G$ and the tuple. This module
states the compact-finite variant and leaves the smooth formulation unchanged.
