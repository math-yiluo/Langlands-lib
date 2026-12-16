# Relative scalar sums of exponential chamber weights

For a direction $z$ with pairwise distinct coordinates, `KPLeviClass.chamberWeight`
is the directional limit at $t=0$ of the chamber sum with coordinates $tz$
and factors

$$
\exp\bigl(t(z_i-z_j)a_{ij}(Z,U)\bigr).
$$

Here $Z$ is the ambient centralizer of the semisimple part and $U$ is the
Levi centralizer orbit of the unipotent part. As in `KPLeviChamberComparison`,
the factor is one if the corresponding block vanishes on $Z$.
`tendsto_chamberWeight` proves convergence for arbitrary complex coefficients.
It computes the derivatives at zero and applies `Chambers.chamberSum_limits`.

Suppose the field has characteristic zero and a primitive $n$th root of unity,
Mezo's Assumption 1 holds and $x$ has primary blocks. For block scalars $b$
modulo the diagonal, `chamberWeight_sum` gives

$$
\sum_b \operatorname{chamberWeight}(bx)=\operatorname{chamberWeight}(x^n).
$$

The proof uses `exists_chamber_translate` for every nonzero $t$ and passes
to the limit. One choice of $b$ suffices for all directions and coefficients.
`chamberWeight_product_sum` multiplies this identity over a finite family of
Levi factors with separate scalar quotients, by distributing a finite product
of sums.

The source is Mezo, *Comparisons of general linear groups and their metaplectic
coverings II*, §3, Lemmas 3.2–3.3, pp. 530–531. In the exponential expression,
$a_{ij}$ allows the logarithm of the absolute root factor multiplied by half
the multiplicity coefficient. The result treats those coefficients as data,
uses the type A chamber denominator from `KPChamberSum`, and compares the
two sides along the same fixed direction. Independence of direction and the
identification with invariant distributions are separate questions.
