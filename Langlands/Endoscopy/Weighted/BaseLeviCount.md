# The base Levi mass as a count of integral cosets

The base comparison (16.4.2) in Halleck-Dubé, §16.4, p. 159, involves
unweighted orbital integrals. The following reduction to double cosets
uses the unit tests of Lemma 16.17 and applies to arbitrary complex class
coefficients. It separates the square root of the absolute discriminant
from the sum over integral cosets.

For a regular parameter $b$ and a rational class $c$, use the Levi face
of `C.chartVector 0`, whose zero roots are exactly $S$. Write $L$ for
its group of rational points, $H$ for the stabilizer of the representative
$x_c$, $K$ for the pullback of the ambient integral subgroup, $T$ for
the largest compact subgroup in $H$ and $U$ for the pullback of the
ambient Lie lattice. `RationalLie.CellRow.cosetCount` uses the sum

$$
  \sum_{HgK\in H\backslash L/K}
  1_U(g^{-1}\cdot x_c)\,[T:H\cap gKg^{-1}].
$$

The subgroup in the index is viewed inside $H$. It is compact and
contained in $T$. `LieSumData.cosetCount` writes the sum in the extended
nonnegative reals with a chosen representative of each double coset.
`LocalLieFamily.baseCount` sums its `toReal` values in $\mathbb C$ with
coefficients $\chi(c)$. This convention makes sense even for an infinite
sum of infinite total mass, whose `toReal` is zero. The formula does
not establish finiteness of the set of contributing double cosets.

Assume `C.Integral`, `U.Standard` for the local family and an invariant
frame. `LocalLieFamily.mass_eq_baseCount_of_order` gives

$$
  \operatorname{mass}(b,\chi)=\sqrt{q^{-n}}\,\operatorname{baseCount}(b,\chi)
$$

when $Z$ represents $b$ and the order of the product of $Z(\alpha)$
for $\alpha\in S$ is $n\in\mathbb N$. Here $q$ is the residue cardinality.

The bottom value of the Levi block equals the mass. The face formula
identifies that value with a sum of class terms. On this face the
relative weight space is zero, so the weight is one by
`projectedWeight_bot`. Equivariance of the Lie inclusion and stability
of the lattice under integral points give right $K$-invariance.
`faceMeasures_standard` supplies the normalization of $T$ and the cell
row gives $K$ volume one. Thus `LieSumData.unitTerm_eq_count` and
`weightedCount_eq_cosetCount` give the displayed count with its
discriminant factor. In an ordinary chart `face_discriminant` identifies
the discriminant in the separable closure with the same product on $S$
for every class. Regularity makes this product nonzero. Restricting
the valuation to the ground field and using
`residueNormalizedAbsoluteValue_of_ord_eq` gives the scalar above.
