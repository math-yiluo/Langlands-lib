# Weyl integration of a power-fibre relation

`PowerTransfer.AveragedMatch` asks that the linear function $f$ and the anti-genuine average of the covering function $\widetilde f$ satisfy `KPHeckeIntegralIdentity` at every $t$ with regular semisimple $t^n$. The average over the coefficient group $A=\mu_n(F)$ uses the weights $\varepsilon(a)/\#A$ at the arguments $a u$.

The theorem `PowerTransfer.integral_transfer` adapts `KPRankTwoWeylPower` and `KPRankTwoOrbitTrace` to arbitrary rank $r$ and twist parameter $c$. Write $p$ for the projection and $S$ for the corrected star lift. The theorem assumes `KPWeylTorusPowerIntegralStatement`, characteristic zero, positive $n$, a measurable projection from a standard Borel cover with measurable multiplication, a left-invariant measure $\mu$ with Haar pushforward, and integrability of both products below. Given the averaged match, take functions $\theta,\Theta$ with conjugation invariance on the regular loci and coefficient covariance $\varepsilon$ for $\Theta$. Assume $\Theta$ vanishes over regular nonpowers and that for regular $x^n$ one has

$$C\Delta(x^n)\Theta(S(x))=\sum_{t^n=x^n}\Delta(t)\theta(t)\varepsilon(S(x)/S(t)).$$

Here $\Delta$ is `kpWeylDiscriminantFactor`, and the ratio in the coefficient group is `kpTwistedStarLiftRatio`. Then

$$C\int \widetilde f\Theta\,d\mu=|n|_F^r\int\theta f\,d(p_*\mu).$$

The proof uses `kernel_average` to descend the covering product. On regular orbits the descended product is the covering character factor times the anti-genuine average of the test. On a nonempty fibre, changing the star lift from $S(x)$ to $S(t)$ absorbs the character of their ratio into the covering orbital integral. Applying the match term by term proves `orbit_fibre`, with the two Weyl factors combining to give the square in the integration weight. On an empty fibre both sides vanish.

`integral_of_fibres` applies the Weyl integration formula and the assumed change of variables on each rational Weyl torus. Centralizers at a regular power and at each root agree. Uniqueness of compatible quotient measures identifies the transported orbital measures, and the rational Weyl group factor is constant on the torus. This leaves the torus power Jacobian $|n|_F^r$.
