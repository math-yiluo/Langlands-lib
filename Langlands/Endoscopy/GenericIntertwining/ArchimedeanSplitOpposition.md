# Opposition of the split Weyl lift

The split comparison in AGIKMS v3, §2.6, pp. 52–53 uses the full root group in the integral of §1.7, pp. 24–25. For a `SplitRadical` with a Weyl lift from $P$ to $P$ represented by the image of the pinned matrix, this module derives the sign of the half sum of roots from that geometry.

The injective map `SplitRadical.projection` identifies the nilradical subgroup $N$ with the integration quotient. Hence if $n\in N$ and $w^{-1}nw\in N$, the class of $n$ is the class of $1$, so $n=1$. Exponentiation on the nilradical is injective and compatible with conjugation. Thus `eq_zero_of_mem` gives the corresponding vanishing statement on the Lie algebra.

Write $S$ for `w.split`, induced by $\operatorname{Ad}(w^{-1})$. A positive root $\beta$ has a nonzero root vector whose image has weight $\beta\circ S^{-1}$ by `root_map`. If the latter were positive, the vanishing statement would give a contradiction. Regularity rules out zero evaluation at the defining regular element, so `opposite` gives positivity of $-\beta\circ S^{-1}$. This injective map permutes the finite positive system. Multiplicities agree by conjugation of root spaces and `ParabolicPair.finrank_rootSpace_neg`. Reindexing the sum gives `rho_split`, namely $\rho(SX)=-\rho(X)$.

`law` supplies the sign to `SplitRadical.measureLaw`. The resulting `standardOperator` for unitary inducing data on $\Re\nu(H)>0$ realizes the Weyl integral against the pushed-forward root measure by `realizes_standard`. Neither a separate Jacobian hypothesis nor an opposition hypothesis is needed.
