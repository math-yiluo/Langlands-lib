# An orbital criterion for the columns at the inducing Levi

The ordinary character setting is that of Arthur, *A stable trace formula I*, §3, pp. 38–39. The application concerns the compound expansion of §6, pp. 88–89, formula (6.6) on p. 89,
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
   \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
This is a derived sufficient condition for `HeightCuts.TestedColumn`. It assumes measured orbital formulas and character densities. It does not establish those hypotheses for reductive groups or prove (6.6).

## Representatives of orbital classes

Let the slots $w$ correspond to the places by $e$. For each slot take `Tests` data $A_w$ and a linear realization $t_w$ of its test space by continuous compactly supported functions on $H_w$. An `OrbitalPresentation` supplies sigma-finite bases $(S_w,\nu_w)$, labels, `OrbitalCoordinates` for the input measures and parameters, and orbital indices $o_w$ with scales $s_w$. For every test $z$ it requires
\[
 V^w_{t_w(z)}(r)=s_w(r)\,A_w.\mathrm{orbital}(o_w(r))(z)
 \quad\nu_w\text{-almost everywhere},
\]
where $V^w$ is integration along the given coordinate fibre with its Jacobian. For a tensor $q$ of quotient classes and a joint test $f_0$, `Matches` requires output `ClassChart`s $T_i$ with the given output parameters in slot order, over the same product base and label, such that almost everywhere
\[
 \Big(\prod_w s_w(r_w)\Big)\operatorname{evaluate}
   \big((A_w.\mathrm{eval}(o_w(r_w)))_w,q\big)
   =\sum_i d_i V^{T_i}_{f_0}(r).
\]
With finite slot, place and row sets, second countable Borel input spaces and sigma-finite input measures finite on compact sets, `classMatch` gives `ClassMatch` for **any** linear sections $u_w$ of `classOf`, with lifts $t_w\circ u_w$. Indeed the orbital value on the representative equals the quotient evaluation on its class. Apply `OrbitalCoordinates.classMatch`.

## Application at varying heights

Fix a branch, `HeightCuts`, a tuple of local character labels $a$, a finite row $d$ of unitary classes with `RowModels` on its support, a realization of level kernels, and points $s(x)$ on the level domain indexed by the measured height space. `slotTests` takes the test system of each local inducing Levi in the branch. The local input spaces are also assumed Hausdorff. Parameters on the input spaces and local height kernels, the maps $t_w$ and the regular densities may depend on $x$.

Assume `Good` on both sides at almost every height. For each slot and each test $z$, assume almost everywhere in height that the local character at label $a_{e(w)}$ applied to the cut of `classOf` $z$ equals
\[
 \int t_{x,w}(z)(y)\,\rho_{x,e(w)}(p_{x,w}(y))\,dx_w(y).
\]
For every outer and middle index take the realized kernel $K$ and middle test $b$ as in `TestedColumn`. The full test is $f=(K*b)*K^*$ with the level measure `dg`. Use `inducingTensor` on `K.test b`, which includes the central projection with `dz` and the level character. Use $f_0(y)=f(s(x)y)$ **before** projection on the output side, with the product of the specified local Haar measures $dy_v$. Assume at almost every height that an orbital presentation matches this tensor and slice with row $d$ on its support. Also assume that for each support entry $i$, place $v$ and fixed tuple $y$ the `atPlace` trace on $f$ equals
\[
 \int f\big(s(x)y[v\gets z]\big)\,\rho_{x,v}(p'_{x,i,v}(z))\,dy_v(z).
\]

`tested_of_orbital` uses surjectivity of the quotient maps to choose linear sections once, independently of height. The previous comparison applies at almost every height. The local input character formula applies separately to each chosen representative. `ClassMatch.probed_ae` therefore gives the required probes, allowing the exceptional heights in that formula to depend on $z$. The resulting `TestedColumn` is the hypothesis used for row identification in `ProbeColumns`.
