# Compact representatives for the quotient by a filtration stabilizer

`Langlands.Endoscopy.Tempered.gradedCompact` proves `GradedCompactStatement`. Write $U_a=\sum_{i\ge a} W_i$. The subgroup $P$ consists of elements mapping $U_a$ into itself for every $a$. Inverse closure follows by restricting each injective linear operator to the finite-dimensional subspace $U_a$, where injectivity implies surjectivity.

For each $g\in G$ transport the grading by $g^{-1}$. It still spans, is independent and has the requisite orthogonality. Apply `gradedAxes` to find $k_g\in K$ and integers $d_g(j)$ so that $b_g=k_g g^{-1}$ sends $U_a$ to the coordinate subspace supported on $d_g(j)\ge a$. Every $d_g(j)$ indexes a nonzero $W_i$. Indeed, pulling back the $j$-th axis vector gives a vector in $U_{d_g(j)}$ outside $U_{d_g(j)+1}$.

Independence and finite dimensionality give finitely many possible nonzero degrees and hence finitely many functions $d_g$. If $d_h=d_g$ then $b_g^{-1}b_h\in P$. For each assignment in the image choose such an $h$ using a right inverse on the image. The equality
$$
g=(b_g^{-1}b_h)(b_h^{-1}k_g)
$$
shows that finitely many translates of $K$ meet every left coset. Their union is compact, which proves compactness of the quotient.
