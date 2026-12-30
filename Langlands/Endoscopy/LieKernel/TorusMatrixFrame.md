# Matrix estimates for the diagonal frame

This module connects the matrix height used in `RegularTorusCutoffStatement` to the estimates in `TorusBlockProfile`. It supplies two ingredients for passing to a basis in which the centralizer acts diagonally.

## Extending the absolute value

`extend_abs` starts with the complete ultrametric norm on the local field $F$ supplied by `LocalGalois.localNormedField`. The comparison `HarmonicAnalysis.haarAbsoluteValueComparison` gives an exponent $r>0$ for which the $r$-th power of this norm equals the residue-normalized absolute value on $F$. On the algebraic closure use the $r$-th power of the spectral norm. Multiplicativity and the ultrametric inequality persist under a positive power. The extension property of the spectral norm now gives exact equality with the residue-normalized absolute value on $F$. This permits the later height identity for the original rational matrices.

## Changing basis

Let $R$ be a homomorphism into invertible matrices over an ultrametric normed field, with continuous matrix entries and a finite nonempty coordinate set. Write $N(M)$ for `glNorm`, the largest absolute value of an entry of either $M$ or $M^{-1}$. If $h(g)=\log N(R(g))$ and $P(g)=Q R(g) Q^{-1}$, submultiplicativity and $N(Q^{-1})=N(Q)$ give

$$
\log N(P(g))\le h(g)+2\log N(Q).
$$

`log_conj` also applies to the inverse change of basis. If $P(t)$ is diagonal with entries $c_i(t)$ in the units, then $|\log |c_i(t)||\le B$ for all $i$ bounds $N(P(t))$ by $e^B$, using the reciprocal diagonal for the inverse. This gives the required height bound on the subgroup.

The ultrametric sum estimate bounds the operator norm for the maximum norm by the largest absolute value of a matrix entry. Thus `matrix_frame` uses multiplication by $P(g)$, weights $\log |c_i(t)|$ and the positive constant $2\log N(Q)+1$. Finally, near the identity the entries of $P(g)-1$ have absolute value strictly below one by continuity. Applying the same operator estimate to this difference proves `Small` throughout that neighbourhood.
