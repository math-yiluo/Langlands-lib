# Restricting an integrated identity to height zero

Arthur uses archimedean multipliers on tests with a height restriction in *A stable trace formula III*, §4, pp. 44–46. This module derives an analytic step for passing from an identity on the ambient group to one on its height-zero subgroup.

A `Chart` identifies a group $A$ homeomorphically with $V\times H$, where $V$ is a finite-dimensional real inner product space, and carries product multiplication with addition on $V$ to multiplication in $A$. Write $e$ for the map to $A$. `Chart.haar` proves that transporting Lebesgue measure times Haar measure on $H$ gives Haar measure on $A$. Left translations correspond to translations in the two factors, and the homeomorphism preserves compactness and openness.

Given a representation $\rho$ of $H$ on a complex Banach space, `Chart.twist` acts at $e(v,h)$ by
$$e^{-2\pi i\langle v,\xi\rangle}\rho(h).$$
Additivity of the inner product in $v$ gives the representation law. Continuous orbit maps remain continuous.

Let $f,g$ be continuous compactly supported scalar tests on $A$. `Chart.integral` assumes that on a vector $u$ with continuous orbit map, the integrated action of $g$ equals $c$ times that of $f$ for every twist, with one common scalar $c$. It proves the same identity for $h\mapsto g(e(0,h))$ and $h\mapsto f(e(0,h))$ acting through $\rho$.

The proof changes variables to the product and takes the difference of the two vector integrands. Its integral over $H$ is an integrable continuous function of $v$, since the projection of the compact support supplies a common compact set for integration. Fubini and the twisted identities show that its Fourier transform vanishes. This transform is therefore integrable, so vector-valued Fourier inversion gives the result at zero without a decay assumption on the individual twisted integrals. Compact support also gives integrability on the zero slice by projection to $H$.
