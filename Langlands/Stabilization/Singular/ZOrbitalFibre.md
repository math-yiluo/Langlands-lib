# Orbital integrals over a rational fibre of a z-extension

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), uses a z-extension in the proof of Proposition 8.2, p. 391, and gives the rational and stable denominators in §§9.1–9.2, pp. 391–392. The comparison below uses those denominators on a single rational fibre. It combines `ZLiftFibre`, `ZOrbitProjection` and `ZCharacterAverage` and is separate from Theorem 9.6.

Let $F$ be a number field and $Z\xrightarrow{i}H\xrightarrow{p}G$ a z-extension of connected reductive groups, so the fppf kernel is a central induced torus and $H_{\rm der}$ is simply connected. Write $\pi$ for the adelic projection, $K$ for its kernel and $\delta$ for the diagonal embedding of $H(F)$. Fix semisimple $x,a\in H(F)$ with $y=p(a)$ stably conjugate to $p(x)$ using the neutral centralizer. The reference lift $a$ need not lie in the geometric class of $x$.

Let $L$ consist of the rational conjugacy classes geometrically conjugate to $x$ and mapping to the rational conjugacy class of $y$. Put $A=G_y(F)/G_y^\circ(F)$ and $B=(G_y/G_y^\circ)(F)$. `ZOrbitalFibreStatement` asserts that $L$ is finite and nonempty and admits `ExactZLifts`, representatives $r_c$ with $p(r_c)=y$. For any such system the centralizers of $\delta(r_c)$ in $H(\mathbb A_F)$ all equal the centralizer $I$ of $\delta(a)$. Give the groups and left quotients their Borel structures. With a common measure $\nu_H$ on $I\backslash H(\mathbb A_F)$ write
$$
 O_t^H(u)=\int_{I\backslash H(\mathbb A_F)}u(h^{-1}\delta(t)h)\,d\nu_H,\qquad
 S(u)=\sum_{c\in L}|B|^{-1}O_{r_c}^H(u).
$$
For a two-sided Haar measure $dz$ on $K$, a continuous unitary character $\chi$ of $K$ trivial on its intersection with $\delta(H(F))$, and $f\in C_c(H(\mathbb A_F))$, the statement asserts
$$
 P_\chi f(h)=\int_K f(zh)\chi(z)^{-1}\,dz,\qquad S(P_\chi f)=|A|^{-1}O_a^H(P_\chi f).
$$
This uses the actual fibre size and the transformation law at equal images.

Write $J=G_y^\circ(\mathbb A_F)$ inside $G(\mathbb A_F)$. Take Haar measures on both ambient groups and two-sided Haar measures on $I,J$ with `OpenProjection.SameKernel`, and compatible quotient measures $\nu_H,\nu$. This condition uses a common kernel measure for the two Weil formulas. For every $g\in C_c(G(\mathbb A_F))$ there is a compact continuous $f$ with $P_1 f=g\circ\pi$, and every such $f$ gives
$$
 S(P_1 f)=|A|^{-1}\int_{J\backslash G(\mathbb A_F)}g(t^{-1}yt)\,d\nu.
$$
The value of $dz$ used to choose a lift can be fixed independently of the common kernel normalization. These identities use total integrals on the orbital quotients. They compare the displayed component-weighted terms and do not include Tamagawa coefficients or a transfer assertion for arbitrary central characters.
