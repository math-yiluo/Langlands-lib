# Characteristic polynomials and negative root evaluations in torsion coordinates

`BlockStar.torsionCoordinateSpectrum` proves `TorsionCoordinateSpectrum F E r`. Take a rank $r$ invertible operator over $F$ expressed in coordinates over a finite family of finite separable extensions $L_i$. Take an algebraically closed ultrametric normed extension $E$ of $F$ into which the $F$-embeddings of each $L_i$ are continuous. Suppose one sequence of positive even powers of the coordinate matrices tends to scalars $x_i$ generating the product of the fields as an $F$-algebra. Assume $x_i^m=1$ for a common positive $m$ with $|m|_E=1$.

Write $P$ for the characteristic polynomial in $E[X]$ and $Q_{i,σ}$ for the coordinate characteristic polynomial embedded by $σ:L_i\to E$. Then $P$ is the product of the $Q_{i,σ}$, and for fixed $i$ the distinct embeddings give coprime polynomials. For every root $a$ of $Q_{i,σ}$ we have
$$
 |a|=1,\qquad |P(-a)|=|Q_{i,σ}(-a)|.
$$

The negative evaluation is motivated by the second entry in `kpStarSecondEntry`. As in `ScalarCoordinateWeyl`, projection onto a coordinate gives divisibility by `scalarCoordinateCharpoly`, and `embeddings_separated_by_generator` separates the scalar limits. By `tendsto_root_powers_of_scalar_limit`, the powers of each root tend to the corresponding scalar image. The ultrametric inequality gives norm one for each root, and uniqueness of limits rules out common roots between distinct embedded coordinates. Comparing degrees using the dimension of the product space gives the factorization.

For a root $b$ of any other embedded coordinate, the powers of $-a$ have the same limit as those of $a$ by evenness. Thus `kpTorsionRootSeparation` gives $|1-(-a)/b|=1$, hence $|-a-b|=1$. Expanding the other monic factors at $-a$ as products over their roots proves the evaluation identity.
