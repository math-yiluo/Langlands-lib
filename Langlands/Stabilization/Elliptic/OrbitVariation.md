# Variation of the first class under adelic conjugacy

`OrbitVariationStatement` gives a regular-case formulation of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §6.4, p. 382, and the image calculation in the proof of Theorem 6.6, pp. 383–384. For $\gamma$ in the specified stable class and $y$ its first class, it asserts

$$\{y' : y'\text{ is a first class of }k\gamma k^{-1},\ k\in G(\mathbb A_F)\}
=\{y' : y'/y\text{ satisfies `IsTorusVariation`}\}.$$

The order of the quotient comes from the right torus action in §6.2. If $g$ and $g'$ transport $\gamma$ and its conjugate to $\psi(\gamma_0)$, the element $d(g')k d(g)^{-1}$ is in the transported centralizer torus. Writing it as $\psi(t)$ changes the representing cocycle by $t\,\sigma(t)^{-1}$ in the coordinates of the maximal torus. The converse in the statement concerns realizability of the resulting class **modulo diagonal points**. The statement includes no assumption that arbitrary adelic points of the torus quotient lift to the reductive group.
