# Incident orbits for variable regular frame masses

`NormalizedIncidentStatement` is a reduction for the signed orbital integral calculation. It combines the types of normalization in `Tempered.NormalizeFrameStatement` and `Tempered.IncidentChoiceStatement`. The ratio in its hypothesis is the one in `SignedSeparableSlicesStatement`.

Fix a square ray with step $s^2$, a row $A$ of orbit terms, and regular terms $N_r$ representing the regular distributions of a germ $D$. Assume each regular orbit is preserved by $s^2$ and its frame mass $c_r$ is positive. The index $j$ is incident to $r$ when the base point of $N_r$ lies in the closure of the union of the dilated orbits of $A_j$, including dilation by $1$.

Suppose every reweighting $w$ gives regular slices with coefficient $\Delta$ whenever
$$
w_j=\Delta_r a_j/c_r
$$
on all incident pairs. The $a_j$ may be arbitrary complex numbers. The statement gives regular representatives of frame mass one with the same base points and distributions $c_r D_r$. In this normalization the germ uses inverse rescaling of its regular coefficients. For **any** row, the regular slice condition with coefficient $\Delta_r$ in this normalization is equivalent to that with coefficient $\Delta_r c_r$ in the original normalization.

For each $r$ there is exactly one incident index $J(r)$ and $a_{J(r)}$ is nonzero. For every $w$, the original regular slices hold with coefficient
$$
\frac{w_{J(r)}}{a_{J(r)}}c_r.
$$
It equals one if an incident weight equals $a_j/c_r$. The result presupposes the stated family of slice identities. It does not compute transfer factors or supply orbit coverage.
