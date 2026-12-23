# From smaller stable expansions to an endoscopic expansion

`EndoscopicExpansionStatement` isolates the two deductions in the proof of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.9, pp. 294–296. The proposition on p. 295 has the form

\[
 I_{\widetilde M}^{\widetilde G,\mathcal E}
   (\mathbf M',\xi(a)\delta,f)\sim
 \sum_{\widetilde L}\sum_{J\in\mathcal J_{\widetilde M}^{\widetilde L}}
 I_{\widetilde L}^{\widetilde G,\mathcal E}
  (\rho_J^{\widetilde L,\mathcal E}(\mathbf M',\delta,a)^{\widetilde L},f).
\]

Fix Haar coordinates, an input `δ` and a test `f`. `Equivalent S d` expresses
the positive power saving on the prescribed root domains. Each conclusion
produces a function equivalent to the weighted integral whose germ at one,
modulo local Haar-null sets, is the indicated sum of tensor evaluations.

* For the quasi-split inner identity case, the same integral occurs on both
  sides of the reduction. The premise gives its ordinary expansion. The
  conclusion uses `rhoIdentityJ` in place of the ordinary `rho`.
* For the other case, `γ a'` represents the translated input on the endoscopic
  Levi. The weighted integral uses `endoscopicWeighted` with the source
  centre index as numerator. At each elliptic ambient parameter the smaller
  stable expansion is a premise on the endoscopic split component. Its terms
  use `stableSum`, thus the transferred test and the stable coefficients
  induced at the projected parameters. The separate root domains `S' t` must
  be controlled along the isogeny with exponent matrix `X.M`. Each intermediate
  Levi satisfies `Factors`, the kernel condition of II.1.15. The conclusion
  pairs the endoscopic coefficient `rhoEndoscopicJ` with the induced evaluation
  `w` constructed from these data. The intermediate centre index occurs once
  as denominator and once as numerator, as on p. 295.

These are implications for specified rows and integrals. Applying them to a
triplet requires the actual translations, root systems, parameter projections,
weighted integrals, compatibility of transfer and restriction, vanishing and
smaller expansions. The statement neither supplies those inputs nor asserts
the general comparison of II.3.8. It also permits the systems of roots modified
by a weight function when the corresponding hypotheses hold.
