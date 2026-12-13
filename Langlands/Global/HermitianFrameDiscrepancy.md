# The real action on the Hermitian fiber expansion

This gives the specialization of the modulation and dilation argument on pp. 73–74 of Weil, *Sur la formule de Siegel dans la théorie des groupes classiques* (1965), to a functional on real triples with the finite test fixed. It uses `HermitianFrameComparison` and `HermitianSmoothTest`.

Write $A=\mathbb R\otimes_{\mathbb Q} B$, $X=A^3$, and $d$ for the dimension of the real skew subspace. `realFrameValue` is the Hermitian value $Q_a$ on $X$ for the diagonal line with symmetric coefficient $a$ and the hyperbolic plane. For a real functional $u$ on $A$ and $t>0$, `frameAction` sends $\phi$ to
$$
p\longmapsto t^{3d}\phi(tp)\exp(\mathrm i u(Q_a(p))).
$$
The action preserves continuity and compact support. On the chart of the fiber with rational value $i$, `hyperbolicValue_skew_last` gives $Q_a(p)=1\otimes i$. Thus `frameIntegral_action` pulls the constant character out of all three integrals. Applying this identity termwise gives `frameSum_eq_action_series` for the separated test.

`masses_eq_of_bounded_discrepancy` takes a functional $D$ with a fiber expansion on continuous compactly supported tests vanishing at singular middle coordinates. The expansion uses the coefficients from `HermitianFiniteTest` and the real fiber integrals `frameIntegral`. Assume for each Schwartz function that the values of $D$ on its transformed tests are uniformly bounded in $t,u$. Choose the normalized `ChartTest` and use its Schwartz extension. Its transformed tests vanish at singular middle coordinates since scalar dilation by a unit preserves invertibility in both directions. The expansion therefore gives the bound on `frameSum` needed for the two mass equalities, under the finite support and box measure hypotheses of `masses_eq_of_frameSum`.

The functional, its expansion and its bound are hypotheses. No global summation identity is asserted here.
