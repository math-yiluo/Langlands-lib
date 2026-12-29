# Inversion from height expansions on mixed pairs

This is a conditional calculation toward Arthur, *A stable trace formula I*, §6, pp. 88–89, especially (6.6), using the level characters of §3, pp. 38–39. The height comparison follows the setting of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.4.6, pp. 1197–1198, and X.4.7–8, pp. 1198–1200.

Fix `FibreInversion` data, including local inverse formulas, the compound branches and their inducing fibres. For a tuple $j$ of local row choices let $c(j)$ be the product of the local inverse coefficients, $\Delta_j$ the branch transfer row, and $T_j(f)=\sum_\rho\Delta_j(\rho)\operatorname{tr}\rho(f)$. Write $R_{v,j_v}$ for the local transferred row functional and $t_v$ for the chosen local trace.

## Matching at the inducing Levi

`Integrated` for a test $f$ and a class $\pi$ asks for a finite list of local test tuples $g_t(x)$ and weights $w_t(x)$ over a common measure space $(X,\nu)$. The ordinary trace must satisfy
$$
 \operatorname{tr}\pi(f)=\int_X\sum_t w_t(x)\prod_v t_v(g_{t,v}(x))\,d\nu(x).
$$
For every $j$ one also requires `InducingFibre.Expansion` with these weights and local values $R_{v,j_v}(g_{t,v}(x))$, using `loc` to identify places. This includes domination and matching of the local tensor evaluations under the branch change of height variables.

`local_inverse` expands the product of the local inverse identities as the sum over all $j$. `on_integrated` obtains the integrable height expression for $T_j(f)$ from `sum_integral` and reindexes its local product. It then brings the finite sum over $j$ inside the integral. At each height one may interchange the two finite sums and apply `local_inverse` to each tuple. This proves $\sum_j c(j)T_j(f)=\operatorname{tr}\pi(f)$ without requiring integrability of the tensor summands separately.

## Recovery of the weighted character

Assume a `KernelRank.Factors.Realization` at the inducing level and `Integrated` on its projected generators $k_i \ast k_b^{\ast} \ast k_i^{\ast}$, where the superscript denotes conjugate inversion. By `on_mixed` the difference of the two linear forms vanishes on the span of the generators. For any complex function $a$ of the level classes, `Realization.interpolate` supplies a test in this span with traces $a(\rho)$ on the union of the finite supports of the $\Delta_j$ and $\{\pi\}$. Thus `mixed_recover` proves
$$
 \sum_j c(j)\sum_{\rho\in\operatorname{supp}\Delta_j}\Delta_j(\rho)a(\rho)=a(\pi).
$$
Finally `mixed_endoscopic_eq` takes $a(\rho)$ to be the invariant weighted character on a given ambient test. Applying `CompoundBranch.transferred_eq` gives equality of the combined transferred form `endoscopic` with `invariantCharacter` on every ambient test. The argument leaves the local inversion and comparison data, level realization and matching on generators as inputs.
