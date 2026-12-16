# Comparing the dual Levi center and fixed coroot lattice coefficients

`Langlands.Endoscopy.Nonstandard.DualCenterData.latticeComparison` proves
[LatticeComparisonStatement](DualCenterCoefficient.md). Write $\Omega$ for
the orbit labels, $L$ for the Levi labels and $P(S)=\prod_{u\in S} b_u$
for the product of the rational scales on a set of labels.

The hypotheses identify the full and Levi fixed-lattice indices with
$P(\Omega)$ and $P(L)$ respectively. These two equalities are the only
link required between the center data and the lattices.
[fixedOrbitIndex](FixedOrbitIndex.md) gives such formulas for a
`SimpleCorootMatching` with the same labels, Levi subset and scales.

For any clearing `N`, the [normalization formula](DualCenterCoefficientProof.md)
`(coefficient D N).1` gives $P(\Omega\setminus L)$ for the dual-center
coefficient. By [CommonAction.coefficient](LatticeCoefficient.md) the
lattice coefficient is the full index divided by the Levi index. Thus the
rational equality to prove is

$$
 P(\Omega\setminus L)=\frac{P(\Omega)}{P(L)}.
$$

Each $b_u$ is positive by `D.positive`, so $P(L)\ne 0$. Clearing the
denominator with `eq_div_iff` and commuting the two factors gives
$P(L)P(\Omega\setminus L)=P(\Omega)$. This is exactly the partition by
membership in $L$ in `Fintype.prod_subtype_mul_prod_subtype`. Empty products
are one, so the argument includes both $L=\varnothing$ and $L=\Omega$.

Finally, write $c_{\rm lat}$ and $c_{\rm dual}$ for the two coefficients.
Rewriting by their equality inside the cast to $\mathbb C$ gives

$$
 s_1=c_{\rm lat}\,s_2 \quad\Longleftrightarrow\quad s_1=c_{\rm dual}\,s_2
$$

for every $s_1,s_2\in\mathbb C$, including $s_2=0$. This substitutes the
coefficient in a scalar relation without assuming an orbital integral identity.
