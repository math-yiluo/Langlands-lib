# Proof of the radical chart criterion

`radicalUnimodular` proves `RadicalUnimodularStatement` in two steps.

`RadicalUnimodular.restrict` restricts $T$ to an automorphism $R$ of the
radical $S=\ker B$ and shows $(\det R)^2=1$. Since $T$ preserves $B$ and is
surjective, $Ty\in S$ exactly when $y\in S$. For the nondegenerate pairing
$\beta$, the induced identification of $V$ with its dual turns the isometry
condition into the statement that the dual map of $T$ composed with the
conjugate of $T$ by this identification is the identity. Taking determinants
gives $(\det T)^2=1$ (`RadicalUnimodular.det_sq_one`). The alternating form
descends to a nondegenerate form on $V/S$ preserved by the map induced by $T$,
so the quotient determinant also has square one. The determinant formula for
a preserved subspace, $\det T=\det(T|_S)\det(T_{V/S})$, now gives
$(\det R)^2=1$.

`RadicalUnimodular.chart` turns this into the modular character statement.
The additive Haar scaling factor of $R$ is a nonnegative real number with
square one, hence equals one. Choose a compact neighborhood $K$ of zero small
enough that the volume formula for the chart holds on $K$ and on $RK$ and that
conjugation by $u$ agrees with $R$ on $K$. The preimage of $e(K)$ under
$p\mapsto u^{-1}pu$ is $e(RK)$. These compact sets have the same positive
finite Haar measure by linear Haar scaling and the chart formulas. The formula
for the Haar measure of a conjugation preimage in terms of the modular
character (`ModularCompactAverage.measure_preimage_conj`) then gives
$\operatorname{mod}(u)=1$ by cancellation.
