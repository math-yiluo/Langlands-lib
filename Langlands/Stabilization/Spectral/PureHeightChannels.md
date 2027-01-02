# Separation of pure height exponents along one axis

`PureHeightChannelsStatement` is a derived step for counting rates in the discrete spectrum. Fix a number field $F$, an affine group scheme $G$ with affine and locally finite type structure morphism, a standard parabolic family for $G$, an index $J$, a smooth structure of relative dimension $d$ on $G$ and the adelic differential commutator identity. The family supplies connected reductivity. Write $P=MU$ for the indicated parabolic and $H_P$ for its height relative to an Iwasawa compact $K$.

Let $W,S$ be subspaces of the complex functions on $G(\mathbb A)$ with $n=\dim_{\mathbb C}W$ finite. Let $T$ be a complex-linear map on $S$ taking values in all such functions. `IsPureHeightChannel` associates the central scalars $c$, the complex-valued real-linear exponent $\ell$ on the full parabolic height space, and the scalar $q$ to the following data.

* A nonzero function $\varphi$ on $G(\mathbb A)$ is left invariant under $U(\mathbb A)$ and the canonical positive split centre of $G$. Its infinite slices are plot-smooth with common enveloping centre eigenvalues $c$.
* The normalized action of every positive split element $x$ of $P$ on $\varphi$ is multiplication by $\exp(\ell(H_P(x)))$, using the character logarithm on $P$.
* The section $u$ of $\varphi$ at height zero lies in both $W$ and $S$, with $Tu=q u$. We call $q$ the threshold. Neither subspace needs to be stable under $T$.

There is a natural number $C$ fixed before $K,W,S,T$ and the axis $v$ are chosen. Suppose all heights $H_P(g)$ of norm-one adelic points of $G$ belong to $\mathbb Rv$. There are finite sets $Q,A\subset\mathbb C$ with $|Q|\le n$ and $|A|\le Cn^4+1$. All thresholds belong to $Q$. For two such triples with the same central scalars, if
\[
 \ell(v)\notin A,\qquad q-\ell(v)^2=q'-\ell'(v)^2,
\]
then $q=q'$ and $\ell'=\ell$ or $\ell'=-\ell$.

The axis hypothesis holds in the one-coordinate setting of `isNormOneHeightAxis_corootHeight`. The idea is that the logarithmic exponent vanishes on heights of the positive split centre, so the rate $\ell(v)$ determines the full exponent. The intercept bound in `HeightSectionParametersStatement` and linear independence for distinct thresholds give at most a constant times $n^2$ pairs of intercept and threshold. `RankOneCentralChannelsStatement` compares pairs of these pairs. This accounts for the fourth power. The statement does not require the threshold to be real or construct the space $W$.
