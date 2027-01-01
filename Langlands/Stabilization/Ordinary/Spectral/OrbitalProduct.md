# Product orbital integration

The context is Arthur, *A stable trace formula I*, §3, pp. 38–39, and §6, pp. 88–89. In the compound expansion (6.6) on p. 89,
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
   \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f),
\]
ordinary character comparisons enter through the local test spaces. The result here concerns the orbital criterion in `ClassDisintegration` for such a comparison. It is a derived measure-theoretic argument. It neither constructs the local orbital formulas on reductive groups nor proves (6.6).

## Local data and product chart

For each of finitely many slots $w$, use a second countable space $H_w$ with its Borel measurable structure and a sigma-finite measure $dx_w$ finite on compact sets. Take a continuous parameter $p_w$, a sigma-finite base $(S_w,\nu_w)$ and a label $\ell_w$ on the base. `OrbitalCoordinates` supplies an auxiliary sigma-finite space $(Y_w,dy_w)$ and measurable maps $P_w:S_w\times Y_w\to H_w$ and $J_w:S_w\times Y_w\to\mathbb R_{\ge0}$ satisfying
\[
 (P_w)_*\big(J_w(\nu_w\otimes dy_w)\big)=dx_w,\qquad
 p_w(P_w(r,y))=\ell_w(r)\quad (\nu_w\otimes dy_w)\text{-a.e.}
\]
The second condition uses the unweighted product measure. `value` integrates $J_w(r,y)f_w(P_w(r,y))$ over $dy_w$.

`OrbitalCoordinates.product` constructs a `ClassChart` over $\prod_w\nu_w$ with auxiliary measure $\prod_w dy_w$, coordinatewise point map and Jacobian $\prod_w J_w$. Apply `Langlands.Analysis.weightedProductIntegral` on the full rectangle, using the pushforwards to obtain the target product measure. This proves both integrability and the change of variables for every continuous compactly supported joint test. The measure-preserving `piProdEquiv` regroups pairs of coordinates as a pair of tuples. Pulling back the parameter equalities through the individual projections and this regrouping proves the parameter identity for the chart.

## Orbital normalization

For a pure test, `value_product` splits the fibre integral by `integral_fintype_prod_eq_prod`. Suppose for each $w$ and each quotient test $x$ that the lifted test $t_w(x)$ satisfies
\[
 V^w_{t_w(x)}(r)=s_w(r)\,O_w(r)(x)\quad\nu_w\text{-a.e.},
\]
where $O_w(r)$ is `Tests.eval` at the specified orbital index. `pure_orbital` pulls these equalities back to the product base by quasi-measure-preserving projections and intersects the finitely many resulting conull sets for the given tuple. Thus the product normalization is $s(r)=\prod_w s_w(r_w)$.

Given a tensor $q$, a joint test $f$, a finite row $d_i$, and output charts $T_i$ over the same product base and label with parameters in slot order, `classMatch` assumes
\[
 s(r)\operatorname{evaluate}((O_w(r_w))_w,q)=\sum_i d_i V_f^{T_i}(r)
 \quad\text{almost everywhere}.
\]
`ClassMatch.of_orbital` now gives the comparison for every continuous class weight. The output charts and $f$ need no product decomposition.
