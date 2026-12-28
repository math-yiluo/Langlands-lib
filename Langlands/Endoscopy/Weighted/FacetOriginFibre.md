# Geometric lifts and rational points of a shifted reduction fibre

Write $K=F^{\mathrm{sep}}$, $H=C.\mathrm{point}(h)$, and let $z$ be a geometric point of the split special fibre. The set `OriginFibre.fibre M h z` consists of the points $x$ of the original group over $K$ for which $HxH^{-1}$ is the generic point of an integral section reducing to $z$. This choice of coordinates lets the ordinary Galois action on $x$ express descent to $F$.

## Passage to the full fixer

`fibre_nonempty` uses `OriginModel.reduce_surjective`, the smooth lifting result over the Henselian integers of $K$. Take the generic point of a lift and conjugate it by $H^{-1}$.

Suppose $x$ in this fibre is fixed by every element of $\operatorname{Gal}(K/F)$. By affine Galois descent it comes from a rational point $g$ (`exists_geometric`). [`sectionsEquiv_geometricPoint`](FacetOriginFixerIntegral.md) identifies the section associated to the geometric image of $g$ with scalar extension of the rational section.

The shifted point of $g$ is integral. To prove `integral_le_fixer` the proof verifies both conditions of `Chart.fixes_iff`.

* For any rational character, apply the integral point criterion to its base change. Character values are unchanged under conjugation, and the order of a base field unit agrees with its extended additive valuation. This gives nonnegative order for $g$ and for $g^{-1}$, hence order zero and vanishing valuation height.
* On each root coordinate the shift adds exactly $v(\alpha)$ to the additive valuation, by the valuation of the chosen power of the uniformizer. It fixes the toral part. Thus [`Chart.Shift.splitBound_iff`](FacetOriginFixerIntegral.md) identifies the bounds at $v$ with the origin bounds at the same depth. The adjoint action of the shifted point preserves the depth-zero lattice by integrality. `Chart.splitBound_map_of_zero` propagates this inclusion to every depth at the origin. Undo the shift and use the same inclusion for the inverse to get both directions.

Given the inclusion of the full fixer into the shifted integral subgroup used to define `fixerReduction`, the section chosen by that reduction agrees with the original lift by injectivity of the generic point map. This proves `exists_fixer_of_fixed`.

## Parameters for descent

`TameParametersStatement` is an internal geometric assertion motivated by `OriginSurjectiveStatement`. This module states it and does not prove it. Assume the Waldspurger characteristic bound and rank bound, common normalization of the charts by the given words, realization of the transport, the position condition and a shift. For any origin model and any $z$ whose shifted fibre $U$ is nonempty and stable under the full Galois action, it asserts existence of `TameParameters B U`.

In detail, $f$ restricts to a bijection from $U$ to the open unit polydisc in $K^n$. On an open normal subgroup containing the fixing subgroup of the tame field, $f$ commutes with the Galois action. For every $\sigma$ and $x\in U$, if all coordinates of $f(y)-f(x)$ have absolute value at most $c$ for $y\in U$, the same bound holds for $f(\sigma y)-f(\sigma x)$. For each $c>0$ there is a $K$-linear map $L$, independent of $y$ in this ball, such that every coordinate of
$$
f(\sigma y)-f(\sigma x)-L\bigl(\sigma(f(y)-f(x))\bigr)
$$
has absolute value strictly less than $c$.

These conditions isolate the properties of local parameters needed to average a finite Galois orbit. A tame field of definition allows integral trace weights. The strict error bound is designed to make the displacement of a weighted average smaller when its linear terms cancel. The assertion asks only for these coordinates and estimates. It does not assume existence of a rational lift.
