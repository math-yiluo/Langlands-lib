# Passing from one-coordinate integrals to the joint integral

The intended application is the ordinary character comparison for Arthur, *A stable trace formula I*, §3, pp. 38–39 (weighted characters) and §6, pp. 88–89 (compound forms). Formula (6.6) on p. 89 is
\[
 I_M^{\mathcal E}(\phi',f)=
 \sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
 \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
The height fibres in the ordinary calculation have a product description in `LocalHeightProduct`. A test on the fibre need not be a pure tensor. The following auxiliary lemma allows one local approximation at a time in such an integral. Its coordinate splitting follows the measurable equivalence argument in `KPArchJointFubini`. It does not assert (6.6).

Let $V$ be finite. Each $Y_v$ is nonempty, Hausdorff and second countable with its Borel measurable space and a sigma-finite measure $dy_v$ finite on compact sets. For a continuous compactly supported $f$ on the product, `joint` integrates $f(y)\prod_v w_v(y_v)$ against the product measure for continuous complex weights $w_v$. The `moment` in slot $v$ integrates $f(y[v\gets z])u(z)$ against $dy_v(z)$.

`Approaches` means that the moments of $u_n$ converge to those of $a$ for every choice of the other coordinates and that their absolute values have a common bound $B$ for all $n$ and all such choices. `tendsto_update` then gives convergence of the joint integrals with $u_n$ in slot $v$ to the integral with $a$ there, with arbitrary fixed weights elsewhere.

Lean separates the chosen coordinate using `measurePreserving_piEquivPiSubtypeProd` and `measurePreserving_piUnique`. Fubini expresses the joint integral as the integral of the moment multiplied by the remaining weights. Outside the projection of the support closure of $f$, the moment vanishes. On that compact projection, $B$ times the norm of the remaining product is an integrable majorant. Dominated convergence now applies. This argument requires no uniform bound on the approximating weights themselves.
