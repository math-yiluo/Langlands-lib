# Diagonal blocks of the induced operator on the identity component

This comparison concerns the restriction in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Remark D.2.2, p. 182. The self-map on p. 30 applies a paired Levi action to the values of the normalized operator of pp. 24–25. `Langlands.Endoscopy.Tempered.InducedDiagonalStatement` treats this formula when $G=P H$, with $H$ the open subgroup and $P$ denoting the full parabolic subgroup. In particular this is the geometry expected for even orthogonal induction when the Levi itself meets the other component.

On restricting the inducing space to the connected part, assume a finite decomposition with inclusions $i_d$ and projections $p_d$. Assume intertwining maps $j_{d,z}$ on induced spaces acting as $i_d$ on values over $H$, and maps $k_d$ at zero acting there as $p_d$. The equality $G=P H$ ensures that those values determine a full section. The statement uses the quotient and scalar normalizations, meromorphic continuation, regularity and smooth dual comparisons of `WeylRestrictionStatement`. Each connected section at zero must have a flat lift. The subgroup $K$ defining flatness for full sections lies in $H$ and there in the subgroup $L$ used for the connected sections.

Write $A$ for the paired Levi action. Each diagonal block $p_d A i_d$ must be zero or a specified equivalence $B_d$ from the Weyl translate of the inducing representation to itself. `diagonalSelfMap` uses `none` for a zero block, for example an exchanged summand, and `some` for an equivalence. If $F$ is the full self-map, the conclusion is

$$
k_d F j_{d,0} =
\begin{cases}
0 &\text{for a zero block},\\
\operatorname{Ind}(B_d)T_{d,0} &\text{for a specified equivalence},
\end{cases}
$$

where $T_{d,0}$ is the connected normalized intertwiner. For admissible inductions on $H$, the twisted distribution of $F$ there is the sum of the distributions for these diagonal maps, all with the same Haar measure. This is a formula for one full induction before dividing the full packet sum by the ambient index.

The comparison applies to every projection $p_b$ on the output of the normalized operator with input $j_{d,z}a_z$. For $b=d$ the input projects to $a_z$, and for $b\ne d$ it projects to zero. Thus over $H$ the normalized output at zero takes values in the included $d$-summand. Only then is the paired action applied and the diagonal taken. This allows the full paired action to mix summands. The distribution formula uses the induced resolution of the identity, obtained by evaluating on $H$ and using $\sum_d i_d p_d=1$.
