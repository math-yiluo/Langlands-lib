# Elliptic transfer on matching cuspidal tests

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.1, pp. 456–457, construct the elliptic spectral transfer by the cuspidal trace identity. They use compatibility with central operators and split translations from IV.2.1, p. 443, and the elliptic coordinates of IV.2.2, pp. 443–445. IV.3.4, p. 463, uses the resulting finite expansions with prescribed infinitesimal character. `EllipticCuspTransferStatement` gives this construction conditional on matching and its compatibilities.

Fix elliptic coordinates $F$ and a cuspidal transform $C$ on a subspace $U$ of twisted tests for an inner type group with Haar measure. In particular $p=C.\mathrm{pw}$ is onto, its zero values are the pairings with the elliptic basis, and the basis sizes have finite sublevels. Let $W$ be a `CentralSubspace` on an auxiliary group, so its elements are actual elliptic trace combinations, preserved by central differentiation. Denote the two central actions on tests by $D,D'$.

`CuspMatching` assumes a relation $f\sim g$ between $f\in U$ and auxiliary tests. Each $f$ has at least one match. For each $y\in W$ the value $y(g)$ on matching pairs is a continuous complex linear functional of $p(f)$. For each pair and each real split translation of $p(f)$, there is a new matching pair lifting the translate and giving unchanged auxiliary values on $W$. This expresses the cancellation of split characters after evaluation. Finally an algebra map $\rho$ from the first enveloping center to the auxiliary one satisfies $D_zf\sim D'_{\rho(z)}g$ whenever $f\sim g$.

Under these hypotheses there is a unique complex linear map $\tau$ from $W$ to the elliptic distribution space of $F$ such that
$$
 F.\mathrm{pair}(\tau y)(f)=y(g)\qquad(f\sim g).
$$
It intertwines the central actions via $\rho$. If $y$ belongs to the auxiliary block for $\chi$, the paired vector $\tau y$ lies in the ambient trace block for $\chi\circ\rho$ and every nonzero basis coefficient has this character. Thus a single map works for all matching representatives. The hypotheses leave the geometric matching relation, stability of the chosen auxiliary distributions and the cuspidal transform as inputs. The test identity concerns $U$ and does not assert the extension of IV.3.2 to all tests.
