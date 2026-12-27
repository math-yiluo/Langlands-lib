# The symmetric orbit sign on the rational summand

`SymmetricOrbitRescalingStatement` derives the symmetric part of the
Weil rescaling calculation in the proof of AGIKMS, Lemma D.3.1, p. 187,
from the expansion in geometric root coordinates.

Take a characteristic-zero nonarchimedean local field $F$ with algebraic
closure $K$, a Galois root set $R$, $a$-data and two even, equivariant
families $b,c$ of nonzero scalars. Let $T$ consist of the symmetric Galois
orbits meeting $R\setminus R_H$, and $U$ be the union of these full orbits.
This convention also covers a finset $R_H$ that is not stable.

Let $V$ have dimension $|U|$ over $F$ with the module topology. Suppose
$P_\alpha:V\to K$ are $F$-linear coordinates indexed by the roots, Galois
equivariant and separating on $U$. Assume that two quadratic forms on $V$
have the expansions in $K$

$$
2Q(v)=\sum_{\alpha\in U} c_\alpha P_\alpha(v)P_{-\alpha}(v),\qquad
2q(v)=\sum_{\alpha\in U} c_\alpha b_\alpha P_\alpha(v)P_{-\alpha}(v).
$$

For each nontrivial continuous unitary additive character $\psi$ of $F$,
`RootRescaling` holds from $\psi\circ Q$ to $\psi\circ q$ with sign
$\prod_{O\in T}\kappa_{O.\mathrm{out}}(b_{O.\mathrm{out}})$, equal to the
product of the signs testing membership in the respective root norm groups.
The expansion and coordinates for a particular Lie algebra, as well as the
asymmetric summands, lie outside this statement.
