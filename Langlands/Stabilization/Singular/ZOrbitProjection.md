# Adelic orbital quotients through a z-extension

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), proof of Proposition 8.2, p. 391, uses the projection from an adelic z-extension and lifts of compact sets. The orbital integrals in §9.1, pp. 391–392, use the **neutral** centralizer. `ZOrbitProjectionStatement` gives an adelic comparison for a rational semisimple lift, as a separate application of these constructions.

Let $F$ be a number field and $Z\xrightarrow{i}H\xrightarrow{p}G$ a z-extension of connected reductive groups. Thus $Z$ is an induced central torus, $p$ is the fppf quotient and $H_{\rm der}$ is simply connected. The map $\pi:H(\mathbb A_F)\to G(\mathbb A_F)$ is a continuous open surjection with central kernel $i(Z(\mathbb A_F))$. Each compact subset of the full target group is the image of a compact subset upstairs. This last assertion uses the full adelic groups and does not assert compactness of the inverse image or a comparison of norm-one groups.

Fix semisimple $x\in H(F)$ and $y=p(x)$. Write $a,b$ for their diagonal images, $I$ for the centralizer of $a$ in $H(\mathbb A_F)$ and $J$ for the image of $G_y^\circ(\mathbb A_F)$ in $G(\mathbb A_F)$. The statement gives $\pi(a)=b$, $I=\pi^{-1}(J)$, closedness of $J$ and a homeomorphism
$$
 e:I\backslash H(\mathbb A_F)\longrightarrow J\backslash G(\mathbb A_F),\qquad It\longmapsto J\pi(t).
$$
Here $J$ centralizes $b$. The preimage identity comes from connectedness upstairs and the neutral subgroup comparison for a central quotient.

Use Borel structures, Haar measures $dh,di,dg,dj$ on the groups and subgroups with $di,dj$ also right invariant, and compatible measures $\nu_H,\nu$ on the two left quotients. Impose `OpenProjection.SameKernel` for $\pi$. It requires the Weil integration formulas for the group and subgroup maps with one common kernel measure. Under this normalization $e$ preserves the quotient measures. For every complex function $f$ on the lower group, the orbit integrand for $f\circ\pi$ at $a$ is the pullback along $e$ of that for $f$ at $b$. Their integrability conditions are equivalent and their integrals agree, using total integrals in Lean. This is a comparison for pullbacks. The choice of an auxiliary central character is separate.
