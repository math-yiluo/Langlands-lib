# A transfer quotient and its character sum

`DescentRatioStatement` formalizes the calculation in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.9, pp. 857–862, up to the reduction immediately before (7).

## Parameters and perturbations

The given equivalence `e` identifies the finite index set $J$ with the fibre specified by the two projections and the inertia tests of `DescentParameters`. The homogeneous subgroup $P_0$ is finite. Write $q=(V_S,t)$ and $c_j=\mathrm{dual}(e(j))$. The assumed annihilator criterion identifies $Q_0$ with the common kernel of the characters indexed by $P_0$, as in VII.6.6.

For each ordered pair $j,k$ the hypothesis supplies `DescentRatio.Comparison`. Its local ratio tends to $\delta_k/\delta_j$ along a nontrivial filter. The factorization of pp. 859–861 holds eventually. It has the primed root and `imp` factors in the numerator and the **unprimed** normalized factors in the numerator outside the selected places. The finite set `outside` records the remaining places after dropping trivial terms. At each such place the normalized factors eventually agree, the input from (3).

`Imp` describes the argument of the pairing in (6) after the rational terms have disappeared. `lift` maps the common class to the auxiliary group. Evaluation against the fixed dual element agrees on its image with $c_j$, and on the varying term with a continuous character of `U`. The perturbation tends to the identity in `U`. `Imp.value` takes the inverse pairing. The two indices may use different auxiliary groups and characters.

## Conclusion

With `DescentRootsStatement` for (4), each base point $j$ gives an equivalence $E:P_0\simeq J$ with

$$e(E(p))=p\,e(j),\qquad \delta_{E(p)}/\delta_j=\langle q,p\rangle^{-1}.$$

Thus the sum is $\delta_j\sum_{p\in P_0}\langle q,p\rangle^{-1}$, hence $\delta_j|P_0|$ when $q\in Q_0$. The sum is nonzero exactly when $J$ is nonempty and $q\in Q_0$. The converse in this criterion is an elementary consequence of the calculation and the use of unit-valued constants.

The equivalence with the geometric indices, duality criterion, comparison data and root calculation are hypotheses. The further implication from $q\in Q_0$ to existence of a rational class requires the argument starting at (7).
