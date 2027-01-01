# Joint height weights and central projection

Arthur, *A stable trace formula I*, §3, pp. 38–39, gives the ordinary character setting. The application is comparison of the terms in the compound expansion of §6, pp. 88–89, formula (6.6) on p. 89,
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
   \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
This module derives a compatibility of ordinary level traces with the choice of compact lift. It does not prove the compound expansion.

Write \(H\) for `joint L`, the tuple of local heights. A `HeightWeight` is a continuous complex function \(w\) on the level domain, constant on fibres of \(H\) and invariant under translation by the level centre. This formulation allows a weight on heights modulo central shifts without choosing coordinates on the quotient. `test` multiplies a compactly supported continuous function by \(w\). Central invariance lets one pull \(w\) out of the integral defining `CentralLift.project`. Every local compact subgroup lies in its height kernel, so multiplication by \(w\) intertwines left translation by the product of the compact factors. In particular it preserves finiteness under that action.

Let \(T_f(g)\) be `fibreTrace L dy π f g`, using product Haar on the local kernels translated to the fibre of \(g\). The pushforward measure is concentrated on this fibre. Thus multiplication by \(w\) multiplies the integrated operator and its trace by \(w(g)\). For a realization of the compact factors and a parametrization \(s\) of the fibres taking base measure \(\nu\) times product Haar to the chosen group Haar measure, `disintegration` applies `disintegrate` to the weighted test. It gives integrability and
\[
 \int w(s(x)) T_f(s(x))\,d\nu(x)=\operatorname{tr}\pi(w f).
\]
Here \(f\) is left finite under the product compact subgroup, and \(\pi\) is a level unitary class with the specified central character. By `integrated_eq_of_project_eq` and the compatible quotient measure, the operator on the right agrees for any two such lifts with identical central projections. This proves `integral_congr`. Individual heights may change under central translation, so the conclusion concerns weighted integrals.
