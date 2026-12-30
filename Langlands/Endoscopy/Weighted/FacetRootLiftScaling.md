# Two root lifts of one root differ by a coroot value

The theorem `Facet.rootLiftScaling` compares two lifts of the root $a$ in a chart, with scalars $c$ and $c'$. They differ by the coroot evaluated at $c/c'$, and a character $\chi$ takes the value $(c/c')^{\langle\chi,a^\vee\rangle}$ there.

In $\mathrm{SL}_2$, with the root maps $x(s)=\begin{pmatrix}1&s\\0&1\end{pmatrix}$ and $y(s)=\begin{pmatrix}1&0\\s&1\end{pmatrix}$, the underlying identity is $x(\rho)\,y(-\rho^{-1})\,x(\rho)=\begin{pmatrix}0&\rho\\-\rho^{-1}&0\end{pmatrix}=\alpha^\vee(\rho)\,x(1)\,y(-1)\,x(1)$. The proof derives this from the rank-one relation and from the uniqueness of root maps up to scalars. It puts no condition on the characteristic.

Throughout, $p$ is a split pinning of a group scheme $G$ over a field $k$, $j$ is a root index with root $\alpha$ and coroot $\alpha^\vee$, and $W=$ `p.linkedRootParametrization j` is the linked parametrization of $\alpha$. Each of its root maps $(x_+,x_-)$ represents the corresponding root subgroup and is torus-equivariant. Together they satisfy the rank-one relation.

## The partner of a root map is unique

`linkedScale_eq_one` assumes $k$ has an element $e$ with $e\neq0$ and $1+e\neq0$. Under this assumption, if $(x_+,\,s\cdot x_-)$ satisfies the rank-one relation on the base point, then $s=1$. The proof has four steps.

1. By `ne_zero_of_relationOver`, $s\neq0$. This is where $e$ is used.
2. By `isOppositeFactorPair_weylPoint`, both $(x_+,x_-)$ and $(x_+,s\cdot x_-)$ give opposite factor pairs of the Weyl point built from $x_+(1)$. Here $x_+(1)\neq1$ is `xpPoint_ne_one`, and the pairs are taken from `splitPinnedOppositeFactorPairs`.
3. `RelativeRoot.IsOppositeFactorPair.eq` makes the two negative factors equal.
4. Injectivity of root points (`SplitBigCell.rootPoint_injective`) and of base scalars (`baseScalar_pt_injective`) then gives $s=1$.

`linkedScale_mul_eq_one` is the consequence for rescalings. If $(l\cdot x_+,\,m\cdot x_-)$ satisfies the rank-one relation and $l\neq0$, then $lm=1$. The step `relationOver_scaleHom` moves $l$ to the negative map.

## The scaled Weyl word

For every unit $v$ of the global sections on a test scheme, `rootTriple_scale` in `FacetRootLiftProof` gives
$$x(v)\,y(-v^{-1})\,x(v)=\alpha^\vee(v)\cdot x(1)\,y(-1)\,x(1).$$
It uses torus equivariance of $x$ and the rank-one relation of $(x,y)$.

The three lemmas in `Simple` pass to rational points over the affine test scheme $Z_k$ of $k$.

- `baseScalar_affineTest` identifies base scalars on $Z_k$ with global sections.
- `simpleRootPoint_eq_rootPoint` writes a rational root point as a root point on $Z_k$.
- `simpleRootPoint_scaleHom` reads $(d\cdot v)(t)=v(dt)$.

The section `Rescale` then proves the following.

- `affineUnit s` is the unit of $\Gamma(Z_k)$ given by $s\in k^\times$.
- `characterValue_affineUnit` shows that a character $\chi$ takes the value $s^{\langle\chi,\nu\rangle}$ at the cocharacter $\nu$ evaluated at `affineUnit s`. This uses `CoordinateWeights.characterValue_cocharacter`.
- `simpleRootTriple_scale` is `rootTriple_scale` for rational points.

## Rescaling a pair of root maps

`rootTriple_rescale` assumes $k$ has an element $e$ as above. Let $(x,y)$ and $(x',y')$ be pairs of root maps for $\pm\alpha$, each equivariant and satisfying the rank-one relation. Assume their tangent vectors $\mathrm d x(\varepsilon)$ and $\mathrm d x'(\varepsilon)$ satisfy $c\,\mathrm dx(\varepsilon)=c'\,\mathrm dx'(\varepsilon)\neq0$. Then there is a torus point $t$ with
$$x'(1)\,y'(-1)\,x'(1)=t\cdot x(1)\,y(-1)\,x(1),$$
and every character $\chi$ takes the value $(c/c')^{\langle\chi,\alpha^\vee\rangle}$ at $t$. The proof has four steps.

1. By `exists_eq_scaleHom_comp_of_factor`, there are scalars with $x=l\cdot x_+$, $x'=l'\cdot x_+$, $y=m\cdot x_-$ and $y'=m'\cdot x_-$.
2. Let $d$ be the tangent vector of $x_+$. By `targetMap_scaleHom_comp_gaEpsilon`, the tangent condition reads $cl\,d=c'l'\,d\neq0$. Hence $d\neq0$, $l\neq0$, $l'\neq0$ and $cl=c'l'$.
3. By `linkedScale_mul_eq_one`, $lm=l'm'=1$. With $\rho=c/c'$ this gives $l'=l\rho$ and $m'=m\rho^{-1}$.
4. So $x'(1)\,y'(-1)\,x'(1)=x(\rho)\,y(-\rho^{-1})\,x(\rho)$. By `simpleRootTriple_scale`, this is $\alpha^\vee(\rho)\cdot x(1)\,y(-1)\,x(1)$. Take $t=\alpha^\vee(\rho)$. Its character values are given by `characterValue_affineUnit`.

## Applying the calculation in a chart

`rootLiftScaling` unpacks the two root lifts `C.IsRootLift a c n` and `C.IsRootLift a c' n'`. Each gives a pair of root maps of $\pm\alpha$ for the index $j$ corresponding to $a$, with $c\,\mathrm dx(\varepsilon)$ and $c'\,\mathrm dx'(\varepsilon)$ both equal to the chart root vector `C.raw a`. That vector is nonzero (`C.nonzero`).

The coefficient field is the separable closure $K$ of $F$. It is infinite, because $F$ is (`Langlands.LocalField.infinite_of_isNonarchimedeanLocalField`), so it has an element outside $\{0,-1\}$.

`rootTriple_rescale` then gives the torus point $t$. The word identity, conjugated by the chart element and transported by the base-change equivalence, is $n'=\mathrm{point}(t)\,n$. The pairing $\langle\chi,\alpha^\vee\rangle$ of the pinning equals $\langle\chi,a^\vee\rangle$ of the based datum. This is `LeviCoordinates.pairing`, after `p.isRootDatum` identifies the lattice pairing with the root datum.
