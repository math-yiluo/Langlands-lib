# Uniform codimension bounds on flat pullbacks

`Langlands.AlgebraicGeometry.uniformFlatCodimension` derives the uniform bound
of `UniformFlatCodimensionStatement` in `SchemeCodimension` from the locus
inequality proved by `Langlands.AlgebraicGeometry.flatCodimension` in
`Langlands.AlgebraicGeometry.FlatCodimensionProof`.

For each index $i$, choose a natural threshold $N_i$ for the assumed estimate
on $S_{d,i}$. For a fixed $b$, take the maximum of these thresholds over
`Finset.range (b + 1)`, which includes both $0$ and $b$. If the integer degree
of $d$ exceeds this maximum, it exceeds $N_i$ for each $i \le b$ by monotonicity
of the cast to integers. Flatness of $p_d$ and the given containment then give

$$
i \le \operatorname{codim} S_{d,i} \le \operatorname{codim} T_{d,i}.
$$

Thus any index with $\operatorname{codim} T_{d,i} < i$ must exceed $b$.
This implication also holds when there are no such indices.
