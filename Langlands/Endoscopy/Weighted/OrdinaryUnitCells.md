# Counting ordinary labels at unit places

For a finite chamber partition with compact labels, `Labels.Total` consists
of triples $(c,j,x)$ of a class, a cell in the class and a label in the
cell. If all class coefficients are one, the mass of the height block is
$$
  \#\mathrm{Total}\cdot d,
$$
where $d$ is the common positive density factor.

Indeed the cells cover the support, have finite volume and are disjoint
within each class. The integral over each cell is its volume times its
sample density. The volume equals the number of its labels. Summing first
within each class and then over classes gives `Labels.total_mass`. If
both the density factor and total mass are one, there is exactly one
triple. Each cell has at least one label, so there is exactly one cell
as well.

## Application to ordinary orbits

Suppose the characteristic is prime to the Weyl group order. Assume a
normalized Lie family, an invariant frame and a Levi root set. Let the
parameter be integral with all roots of the chosen toral lift of valuation
zero. The mass for the constant class weight one is one by
`mass_one_of_levi_units`, using the root condition on the Levi. The full
root product has valuation zero by multiplicativity. The discriminant
formula `halfDensity_sq_mul_pow` with exponent zero and positivity then
give $d=1$. Hence `OrdinaryPlace.card_one` counts one ordinary cell and
one labelled cell. This argument uses the mass on the entire block.

All ordinary cell sets are finite by finiteness of the Levi class set
and compactness of the integral orbit support in each class. When the
unit calculation applies outside a finite set of places, restriction to
that set is injective on the product of all cell sets. The product is
therefore finite, as are the restricted tuples satisfying the matching
condition for any twist. This proves `finite_index_of_units` with the
prime, normalization, frame and Levi hypotheses imposed at every place
and the integrality and unit hypotheses imposed almost everywhere.
