# Proof of the bound on packet multiplicities

`starDerivativeBound` proves `StarDerivativeBoundStatement` of the module `Langlands.Endoscopy.CoTempered.StarDerivativeBound`, with the same universe parameters. Write $p_j=s(L.label(j))$. Remove the nonzero factorial denominator from the vanishing hypothesis and expand `packet` as the sum of the $e_{p_j}$. At any coordinate, `DerivativeRank.power_single` identifies the resulting equation with the vanishing of a sum of natural numbers cast to $\mathbb C$. Each summand therefore vanishes at every coordinate, which is the first conclusion $F^{k+1}e_{p_j}=0$.

Fix $q$ and keep just the indices $j$ whose $F^k e_{p_j}$ contributes to $q$. For each of these, `CuspidalDerivative.extract` gives a reduced label $r$ with $Fe_r=0$ and $e_{p_j}\le G^k e_r$. Every natural linear endomorphism preserves the order, so
$$
F^k e_{p_j}\le F^kG^ke_r=k!e_r
$$
by `CuspidalDerivative.factorial`. The contribution to $q$ forces $r=q$.

If there are no such indices the sum is zero. Otherwise $q$ is reduced. The sum of the selected $e_{p_j}$ is bounded by the single vector $G^ke_q$ because the $p_j$ are distinct: $s$ is an embedding and `MultiplicityFree` makes the label map injective. Indeed each coordinate of that sum has either zero terms or one nonzero term, already bounded by the same coordinate of $G^ke_q$. Apply $F^k$ and evaluate at $q$ to get the claimed inequality.
