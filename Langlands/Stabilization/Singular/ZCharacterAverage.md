# Character averaging on the adelic kernel

The z-extension lifting in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), proof of Proposition 8.2, p. 391, motivates a choice of lifts for the orbital integrals of §9.1, pp. 391–392. `ZCharacterAverageStatement` is an auxiliary comparison using `TraceFormula.Ordinary.CentralLift`. The character averaging formula is a consequence of central translation and Haar invariance. It is separate from Theorem 9.6.

Let $F$ be a number field and $Z\xrightarrow{i} H\xrightarrow{p}G$ a z-extension of connected reductive groups, with induced central kernel, fppf quotient and simply connected $H_{\rm der}$. Write $\pi$ for the map of full adelic groups, $K=\ker\pi$, and $\delta$ for the diagonal map of $H(F)$. Use the adelic point topologies, Borel structure upstairs and a two-sided Haar measure $dz$ on $K$.

For a continuous unitary character $\chi$ of $K$ and a continuous compactly supported complex test $f$ upstairs, put
$$
 P_\chi f(a)=\int_K f(za)\chi(z)^{-1}\,dz.
$$
The central integral is absolutely convergent at every $a$. Its value at $za$ is $\chi(z)P_\chi f(a)$. The range consists of all continuous functions with this transformation law and compact support modulo $K$. In the convention of `CentralLift.project` the character argument is $\chi^{-1}$. Every continuous compactly supported test downstairs pulls back to $P_1 f$ for some such $f$ upstairs.

Suppose $a,b\in H(\mathbb A_F)$ have equal image. For $z=ba^{-1}\in K$ their full adelic centralizers agree. On the common left quotient the orbit integrand for $P_\chi f$ at $b$ is $\chi(z)$ times that at $a$. Their integrals have the same relation for any common measure with the Borel structure. For $a,b\in\delta(H(F))$ and $\chi$ trivial on $K\cap\delta(H(F))$, these values agree. The comparison uses total orbital integrals and makes no assertion of smooth compact lifting or of convergence on arbitrary orbits. For a diagonal semisimple point the full centralizer group scheme upstairs is connected by the z-extension hypothesis.
