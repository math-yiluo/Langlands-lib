# Compact centralizer multiplicities on chamber cells

For a normalized local orbit, write $G$ for the ambient group, $H$ for the
stabilizer, $K$ for the compact open subgroup and $T$ for the largest
compact subgroup of $H$. On the cell represented by $g$, the multiplicity
space is
$$
  T/(T\cap gKg^{-1}).
$$
It is nonempty and finite since $T$ is compact and the stabilizer of $gK$
is open in $T$. `LieSumData.UnitCosets.Normalized.volume` identifies the
measure of the double coset in $H\backslash G$ with the cardinality of this
space. This is the index formula `LieSumData.mass_eq_index` with the two
compact masses normalized to one.

`LocalLieFamily.halfDensity` evaluates the positive square root of the
absolute discriminant at the distinguished rational class. Using an ordinary
chart at a regular toral representative shows that the discriminants of all
the classes map to the same root product in the separable closure. Hence
all classes have this same factor. On an integral double coset the indicator
is one, so the density there is the class coefficient times this factor.
`localLabels` records the resulting formulas on the cells of
`LocalChamberCells`. They are unchanged by restriction of chambers and
scaling of heights, giving `globalLabels`.

`HeightBlock.ChamberCells.Labels` records the same two identities for a
general chamber table. A point has a singleton label space. For a product,
take the product of label spaces, multiply coefficients and multiply the
positive factors. The measure identity follows from the product measure on
rectangles. Thus if $X_{cj}$ is the label space and $f$ the common factor,
the cell mass is $|X_{cj}|\,a_c f$. When $a_c=\chi(i(c))$, the inverse
character in `TwistedCellCounts` cancels $a_c$ and leaves residual mass
$bq^r f |X_{cj}|$ at each lattice hit.
