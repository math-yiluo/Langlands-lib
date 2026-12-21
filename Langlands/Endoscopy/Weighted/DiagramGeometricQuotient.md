# Integral cocharacters of the endoscopic quotient

The isogeny chain of Waldspurger, *A propos du lemme fondamental
pondéré tordu*, §5.3, p. 151, passes through
\(T^{\theta,\circ}\to T/\theta\to T'\). The last map identifies the
quotient with the endoscopic torus. See also *L’endoscopie tordue
n’est pas si tordue*, 2006 manuscript §5.9(ii), p. 70, just after (2).

`DiagramGeometricQuotientStatement` gives the integral lattice content
of this identification. Work over an algebraic closure \(K/F\) in
characteristic zero. Let \(\alpha\) be an automorphism of an \(F\)-torus
\(T\) with positive period \(n\), and let \(q:T_K\to U_K\) be a map
to another torus. The hypothesis `IsDiagramQuotient` says that \(q\)
is onto on geometric points with kernel \((1-\alpha)T(K)\).
Write \(\pi=q_*\) and \(\tau=\alpha_*\) for postcomposition on
cocharacters, as defined by `diagramPush`. The result states that
\(\pi\) is surjective and
\[
  \ker\pi
   =\{x:nx\in(1-\tau)X_*(T)\}
   =\operatorname{sat}((1-\tau)X_*(T)).
\]
This is the kernel convention in
[`DiagramTorusQuotient`](DiagramTorus.md).

The integral assertion uses the divisibility of \((1-\alpha)T(K)\).
It lets a lift of a point killed by \(d>0\) be corrected to a lift
killed by \(d\). Evaluation at a primitive \(d\)-th root of unity then
gives surjectivity modulo \(d\). Taking \(d\) annihilating the finite
cokernel gives integral surjectivity. For the kernel formula, the norm
\(1+\tau+\cdots+\tau^{n-1}\) kills every cocharacter in the kernel,
since on points the norm kills the image of \(1-\alpha\). Modulo
\((1-\tau)X_*(T)\) this norm is multiplication by \(n\). The converse
uses torsion freeness of \(X_*(U)\). These observations explain the
derived statement in this file.
