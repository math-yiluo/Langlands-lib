# Comparing tests before evaluating character densities

The ordinary calculation is motivated by Arthur, *A stable trace formula I*, §3, pp. 38–39 and §6, pp. 88–89. Formula (6.6) on p. 89 is
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
 \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
The following sufficient condition for the finite row comparison in `ProbeColumns` separates matching of test integrals from the hypotheses about character densities. Neither the matching for actual transfer nor (6.6) follows without further arguments.

## The test comparison

Let $e:W\simeq V$ identify the slots of an orbital tensor $q$ with the places. For each $w$ take a linear map $t_w$ from the slot space to continuous compactly supported tests on $H_w$, and a continuous map $p_w:H_w\to Z_{e(w)}$. Use measures $dx_w$ on these spaces $H_w$. On the other side take a compactly supported continuous test $F$ on $\prod_v Y_v$, measures $dy_v$, a finite row $d_i$, and continuous maps $P_{iv}:Y_v\to Z_v$. Both joint measures are products.

`ClassMatch` requires an expansion $q=\sum_j c_j\bigotimes_w x_{jw}$ with finitely many terms for which every continuous complex function $b$ on $\prod_w Z_{e(w)}$ satisfies
\[
 \sum_j c_j\int \Big(\prod_w t_w(x_{jw})(h_w)\Big)b((p_w(h_w))_w)\,dx(h)
 =\sum_i d_i\int F(y)b((P_{i,e(w)}(y_{e(w)}))_w)\,dy(y).
\]
This definition imposes the displayed integral identities directly, with no assertion of measure uniqueness. The parameters and their maps are inputs. No character densities enter these identities.

On Borel spaces $H_w$ with sigma-finite measures finite on compacts, `classForm` pairs $t_w(x)$ with $u_{e(w)}\circ p_w$ for a continuous weight $u_{e(w)}$. The integrand is continuous with compact support, which gives integrability and permits addition under the integral. `ClassMatch.product` takes $b(z)=\prod_w u_{e(w)}(z_w)$. The product integral on the left splits by `integral_fintype_prod_eq_prod`. Evaluation on a pure tensor gives the resulting product of local pairings. On the right reindexing by $e$ gives `joint` with weights $u_v\circ P_{iv}$.

## Character limits

In `ClassMatch.probed` the $H_w$ are also Hausdorff. Take $Y_v$ to be the local height kernel with its specified Haar measure, and $F(y)=f(gy)$ for a compactly supported continuous level test $f$. For each $v$ a single `RegularDensity` $D_v$ on $Z_v$ must satisfy `Good` for the map $p_{e^{-1}(v)}$ and all the maps $P_{iv}$ with their respective measures. The prescribed local forms must be integrals of the lifted tests against the first pullbacks of the densities. For each entry and each choice of frozen coordinates, the trace of `atPlace` must equal the slice integral against the corresponding second pullback, using the same Haar measure and action at $g_vz$ as in `CoordinateTrace`.

Apply the product comparison with $u_v$ the continuous probe of $D_v$ at index $n(v)$. It gives `Matches` for every simultaneous choice of indices. `RegularDensity.tendsto_test` supplies the orbital limits and `RegularDensity.tests` the bounded slice moment limits. Together these give `Probed`. For a full convolution and the admissible tensor models in `ProbeColumns`, this supplies the comparison used by `RowModels.row` on taking the index set to be the support of the proposed row.
