# The translated cutoff on the rational diagonal fibre

Write $N$ for the determinant-norm-one adelic matrix group, $\Delta$ for its rational subgroup, $Z$ for its diagonal subgroup and $\Lambda$ for the rational points in $Z$. The map `diagonalFibreMap` sends $\Lambda x$ to $\Delta xg$ for a base point $g\in N$.

Fix the Iwasawa data, the translation $b$ and a compact set $A\subset N$. Write $C_b(R)$ for `splitQuotientCutoff`, $d$ for `diagonalQuotientDegree`, and $I_b(R,g)$ for the real interval determined by the cutoff on the coroot line. For all sufficiently large $R$, simultaneously for all $g\in A$,

$$
 \{\Lambda x : \Delta xg\in C_b(R)\}=d^{-1}(I_b(R,g)).
$$

Indeed, rational multiplication reduces $x$ to the flow at degree $d(\Lambda x)$ times a point $y$ in a fixed compact set of degree-zero elements. Both diagonal idèle norms of $y$ equal one, so translation by $y$ preserves each of the two opposite heights. Apply `splitCutoffFibre_interval` on $A$ and on its product on the left by that compact set. The intervals for $g$ and $yg$ have the same endpoints, which proves the identity of sets.

For a compatible quotient measure $\nu$ on $\Lambda\backslash Z$, `integral_diagonalFibreMap` proves integrability and evaluates the integral for every constant $c\in\mathbb C$ as

$$
 \int_{\Lambda\backslash Z} \mathbf 1_{C_b(R)}(\Delta xg)c\,d\nu(\Lambda x)
 =\operatorname{splitDegreeFactor}(\nu)\,(2R-W_b(g))c.
$$

This follows by pulling the interval integral back along $d$ using `integral_diagonalQuotientDegree`. The weight $W_b$ is `translatedWeight`. The formula retains both diagonal entries modulo their rational points.
