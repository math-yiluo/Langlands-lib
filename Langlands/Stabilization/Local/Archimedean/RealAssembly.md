# Assembly of the real endoscopic theta map

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.6.6, pp. 1094–1096, characterizes the map on a real $K$-space by all its elliptic transfers. This is the assembly step of the proposition on p. 1095. The same step applies to the rational, compact rational and compact rows. It uses the simultaneous compact transfer of IV.3.5 cited there and the height quotient of V.1.2.

For a Levi component `HeightComponent A` gives a manifold $X$, smooth height $H:X\to A$, compact orbital kernel $N$ preserved by height multiplication, and height-preserving translations $r$. Its spaces `I`, `ac` and `fin` are the compact quotient, the almost compact quotient and the subspace with a representative of finite translate span. For a real twisted Levi the intended choices are its real points, real height, regular orbital kernel and left and right compact translations in common height coordinates. Haar coordinates are fixed. Products over the finite component set represent finite direct sums.

`RealTransferChart` identifies the product of the compact quotients with the source of a `SimultaneousTransfer.Diagram` $D$. It supplies the injective compact transfer $T$, matching rows, and compatibility with height multiplication. Its `inverse` hypothesis expresses a compact lifting estimate. Whenever an extended family satisfies the simultaneous equations and its elliptic entries lie at a prescribed level, a compact inverse has representatives whose translate coefficients lie in fixed finite dimensional spaces depending only on that level. The level submodules are parameters, intended to bound finitely many compact types on the targets. This compact input includes the required uniformity in the use of IV.3.5.

Write $\Phi(f,b)$ for the extended family of the first maps at the test class $f$ after a compact height cutoff $b$. The elliptic entries are intended to come from the parameter sums `EndoscopicFamily.theta` with the `principal` convention for the identity case. `Admissible` requires the simultaneous equations for each cutoff, agreement of the elliptic entries after interchanging two cutoffs, and one level for all cutoffs of a fixed $f$. The simultaneous equations include invariance, agreement under relevant restriction and vanishing under irrelevant restriction. This formulation takes these properties of the first maps as hypotheses.

Assume the range description `Presentation` for each height quotient and `FiniteCutoffsStatement`. `RealAssemblyStatement` gives injectivity of transfer on the finite almost compact space and existence and uniqueness of a linear map $\theta$ to that space satisfying
\[
 T\big((b\cdot\theta(f)_i)_i\big)_e=\Phi(f,b)_{\mathrm{top}(e)}
\]
for every $f,b$ and elliptic datum $e$, using `coord` to identify the compact source. This is the defining transfer identity in cutoff coordinates.
