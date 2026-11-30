# The open normal determinant-power subgroup of the covered Levi

Project the actual covered Levi to its linear block coordinates.
In each coordinate, take the quotient of the general linear group
by its determinant-power subgroup. The kernel of the composite
is `coveredLeviPowerSubgroup`. It is normal and consists exactly
of the elements projecting to matrices whose block determinants
are all \(e\)-th powers.

Over a nonarchimedean local field with \(e\) nonzero in the field,
each linear quotient is finite, so the product quotient map has
finite image. With the topology of an open local splitting,
the projection to the linear Levi is continuous. The product
of the open determinant-power subgroups is open, and its
preimage is `coveredLeviPowerOpenSubgroup`.
`coveredLeviPowerEquivContinuous` identifies this nested subgroup
with the full determinant-power preimage in the ambient cover,
with the subspace topologies.

The determinant-power subgroup appears in Mezo, *Metaplectic
tensor products for irreducible representations*, §4, printed
pp. 88–89 (PDF pp. 5–6). Its finite index is used in Step 3. It is the
group \(H_\beta\) lifted to the cover in Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local
field*, §4.2, printed p. 1064 (PDF p. 24).
[Mezo](https://doi.org/10.2140/pjm.2004.215.85),
[Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
