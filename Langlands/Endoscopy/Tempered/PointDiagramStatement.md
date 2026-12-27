# Rational group diagrams for ordinary endoscopy

`Langlands.Endoscopy.Tempered.PointDiagramStatement` compares ordinary Lie diagrams with group diagrams equipped with a rational identification of tori and a lift of the inner conjugation. This is a derived step toward comparison of transfer near the identity for the local character expansion in AGIKMS, Appendix D.4, pp. 188–189.

Fix a nonarchimedean local field $F$ of characteristic zero, a separable closure $K$ and an `OrdinaryContext` for connected reductive affine groups $G,S,H$ locally of finite type. For $h\in H(F)$ and $g\in G(F)$, a `PointDiagram` consists of

* maximal tori $i:X\to G$, $j:Y\to H$ and $k:Z\to S$ over $F$,
* isomorphisms $a:Y\to Z$ and $b:X\to Z$ over $F$, with $a$ admissible for the pinned data,
* a $K$-point of the simply connected cover whose image $s$ satisfies $k(b(q))=s\psi(i(q))s^{-1}$ on $X(K)$ for the inner twist $\psi$,
* rational points $t$ of $X$ and $u$ of $Y$ with $i(t)=g$, $j(u)=h$, and $b(t)=a(u)$.

Suppose $h$ and $g$ are exponentials of the rational Lie vectors $y$ and $x$, respectively. Then an ordinary Lie diagram for $(y,x)$ exists if and only if $g,h$ are strongly regular over $K$ and a `PointDiagram` for $(h,g)$ exists. The rational identification and the lift are part of the group diagram on the right.
