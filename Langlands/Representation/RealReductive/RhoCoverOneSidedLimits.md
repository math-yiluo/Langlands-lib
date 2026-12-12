# One-sided limits of derivatives on the ρ-cover

The module proves that the derivatives of the invariant integral have one-sided limits across
the wall of a single noncompact imaginary root, once a derivative of one higher order is bounded
on \(\tilde H''\). It is the analytic input for the existence of the limits \(L_1, L_2\) in
Harish-Chandra's jump relation (Bouaziz 1994, §3.2, condition I3, printed p. 580).

## Iterated directional derivatives

`wordLineDeriv w φ` is \(D_{Y_1} \cdots D_{Y_k} \varphi\) for a word \(w = [Y_1, \dots, Y_k]\),
with \(D_Y \psi(Z) = \frac{d}{dt}\psi(Z + tY)|_{t=0}\). It depends only on the germ of
\(\varphi\) (`wordLineDeriv_congr`). At a point of differentiability \(D_Y\) is the Fréchet
derivative in direction \(Y\) (`wordLineDeriv_cons_eq_fderiv`), and it preserves smoothness on
open sets (`contDiffOn_wordLineDeriv`).

`exists_tendsto_of_hasDerivAt_Ioo`: a function on \((a, b)\) whose derivative is bounded by
\(M\) is \(M\)-Lipschitz (mean value inequality), so its image of the traces of small balls is
Cauchy, and it has limits at both ends. `exp_mul_I_ne_one`: \(e^{it} \ne 1\) for
\(0 < |t| < 2\pi\).

## The ρ-cover

`rhoCoverCoordinates` sends a point of the ρ-cover to its coordinates in \({}^0G \times
\mathbb C\); `rhoCoverExtend` recovers a function from them
(`rhoCoverExtend_rhoCoverCoordinates`). The lifted curve \(Y \mapsto x \exp^\sim(Y)\) is the
product with the cover exponential `rhoCoverExpOfRoots` of `CartanCoverExponential`
(`rhoCoverCurve_eq_rhoCoverCoordinates`). Its additivity gives
`rhoCoverIteratedDerivative_mul_exp`: \(\partial(u)F(x \exp^\sim Z)\) is the iterated
directional derivative at \(Z\) of \(Z \mapsto F(x \exp^\sim Z)\). By
`cartanRootCharacter_cartanZeroExp`,
\(\xi_\beta(x \exp^\sim Z) = \xi_\beta(x)\, e^{\beta(Z)}\) (`cartanRootCharacter_mul_exp`), so
the exponential coordinates of the regular points near \(x\) form an open set
(`isOpen_setOf_mul_exp_mem_rhoCoverRegularSet`).

## One-sided limits

`exists_tendsto_rhoCoverIteratedDerivative`: let \(F\) agree on the regular points with a
function \(E\) smooth on \(\tilde H''\) (`IsRhoCoverSmoothOn`), with
\(\|\partial(T :: u)E\| \le M\) on \(\tilde H''\). If \(x \exp^\sim(tT)\) is regular for
\(t \in (a, b)\), then \(t \mapsto \partial(u)F(x \exp^\sim(tT))\) has limits at both ends of
\((a, b)\). On \((a, b)\) the function equals \(\psi(tT)\) with
\(\psi = D_u(Z \mapsto E(x \exp^\sim Z))\), smooth on the open set of regular coordinates, and
its derivative \(D_T\psi(tT) = \partial(T :: u)E(x \exp^\sim(tT))\) is bounded by \(M\).

`exists_mul_exp_mem_rhoCoverRegularSet`: if \(\xi_\alpha(x) = 1\) for an imaginary root
\(\alpha\) with \(\operatorname{Im}\alpha(T) = 1\), and \(\xi_\beta(x) \ne 1\) for the other
\(\beta \in P\) except \(-\alpha\), then \(x \exp^\sim(tT)\) is regular for
\(0 < |t| < \delta\). The factors of \(\pm\alpha\) are \(e^{\pm it} \ne 1\), and the others stay
away from \(1\) by continuity. Together,
`exists_tendsto_rhoCoverIteratedDerivative_of_wall` gives the limits
\(L_1\) as \(t \to 0^+\) and \(L_2\) as \(t \to 0^-\).

## Seminorm bounds

`exists_norm_le_of_rhoCoverSchwartzSeminorm_lt_top`: a finite seminorm
`rhoCoverSchwartzSeminorm` of weight \(0\) bounds the derivative pointwise.
`schwartzDerivativeSeminorm_lt_top`: every Schwartz seminorm of a Schwartz function is finite,
also for negative weights, by monotonicity in the weight.
