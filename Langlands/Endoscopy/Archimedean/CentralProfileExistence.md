# A normalized profile for the extra central variables

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.6, p. 439, chooses a Paley–Wiener function on the complexified dual of the fixed split central kernel with value one at zero. `PW.CentralProfileExistenceStatement` gives this choice in real orthonormal coordinates for every dimension $c$ and every prescribed positive radius $r$. The profile is entire, takes the value one at zero and satisfies for each $N\ge 0$ a bound
\[
 (1+\|w\|)^N e^{-r\|\operatorname{Re} w\|}|\varphi(w)|\le C_N
\]
throughout $\mathbb C^c$. The radius is an upper bound on the exponential type.

The freedom to prescribe the radius is a derived refinement. One can take a product of transforms of smooth bumps supported in sufficiently small real intervals, each normalized to have integral one. The empty product covers dimension zero. Together with `PW.PaleyWienerCentralStatement` this supplies the analytic profile for the section before imposing Weyl invariance.
