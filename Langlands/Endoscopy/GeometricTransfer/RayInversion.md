# Local injectivity by regular inversion

This is the infinitesimal argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.9 (3), p. 139. The source and target spaces are orbital quotients and the localizations use prescribed supports as in `ArchLocalization`.

For a source direction $R$, `Inversion` records finitely many target directions $Q_j$ with indices $e_j$, approaching the target supports, and the regular identity
$$
 I_{R(t)}(x)=\sum_j a_j(t)\,SI_{Q_j(t)}(L_{e_j}x)
$$
for all sufficiently small $t>0$ for each $x$. The coefficients must be bounded near zero on the positive side. `ofBlock` obtains this identity from the forward matching equations of a finite block by applying its left inverse at each regular point. The bound on its row can for example be verified by `RayJet.bounded`. The indices $e_j$ need not be distinct.

When all $L_e x$ localize to zero, `ArchOrbital.Ray.flat` annihilates every Taylor coefficient on each target ray. Finiteness gives a common positive interval where the extensions agree with the regular orbital evaluations. `Inversion.flat` now applies `RayJet.recover` to obtain zero coefficients on $R$.

`Directions` requires regular inversion on a family of directions whose Taylor evaluations separate the source localization. `Directions.zero` deduces that $x$ localizes to zero. A local map commuting with all the global transfers is therefore injective by `Directions.injective`, since the source localization is a quotient. Existence of separating directions and verification of the regular matching and bounds for a given datum remain geometric hypotheses.
