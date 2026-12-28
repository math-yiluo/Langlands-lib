# The fourth factor on an ordinary diagram

The group transfer factor in the local comparison behind AGIKMS Appendix D.3–D.4 uses the quasi-split inner form $S$ of $G$. The Lie algebra orbital integrals use $G$ itself. `DiagramDiscriminantStatement` identifies Langlands–Shelstad $\Delta_{IV}$ with the ratio of the normalized Lie discriminants on the two sides, keeping the conjugator needed in $\Delta_{III_1}$.

Let $F$ be a nonarchimedean local field of characteristic zero with separable closure $K$. Let $G,S,H$ be connected reductive, and let an ordinary endoscopic context and a regular Lie diagram for $y\in\mathfrak h(F)$ and $x\in\mathfrak g(F)$ be given. Suppose $h$ and $g$ are exponentials of $y$ and $x$, respectively, in the sense of `IsLieExponential`.

Then `ChartRows.FactorPoints` is inhabited. Its point $p$ on the torus of $H$ maps to $h$. Its image under the admissible torus isomorphism is the coefficient point of an exponential $v$ of the diagram's torus coordinate in $S$. The inner twist of $g$ is carried to the resulting point of $S$ by conjugation with the image of the diagram's lift. Its centralizer there is contained in the specified torus. With the residue-normalized absolute value,
$$
\Delta_{IV}(p)=D_{\mathfrak g}(x)^{1/2}/D_{\mathfrak h}(y)^{1/2},
$$
where each $D$ denotes the absolute value of the determinant of the adjoint Lie operator modulo its kernel.
