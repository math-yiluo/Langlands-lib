# Uniform estimates for linear maps of toral values

For a local field $F$ with separable closure $\Omega$, `ToralJet F N Z`
means that every character value of $Z$ has additive valuation at least
$N$, with the normalization from $F$.

`LocalModel.toral_lattice_bound` fixes a smooth integral model and a
linear map $f$ over $\Omega$ from toral values to Lie vectors. It gives
one integer $N$ for all finite unramified stages. If `ToralJet F N Z`
holds and a vector over the upper field has geometric realization $f(Z)$
through the chosen identification of separable closures, then the vector
lies in the Lie lattice of the extended model.

To see the bound, expand a toral value in the duals of an integral basis
of the character lattice. For each coefficient of the linear map in
finite coordinates, choose a nonnegative integer offsetting its negative
valuation, using zero for a zero coefficient. The maximum of these finitely
many integers works simultaneously by the ultrametric inequality. This
is `toral_integral_bound`.

Apply this estimate in the coordinates of a lattice basis over $F$.
Naturality of finite Lie coordinates identifies each extended coordinate
with the corresponding geometric value. The closure identification preserves
integrality, and on the upper field the valuation bound is equivalent to
membership in its valuation ring. The lattice criterion in `CommutingBasis`
then gives the claim.
