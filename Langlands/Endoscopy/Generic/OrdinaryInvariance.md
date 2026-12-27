# Invariance of the ordinary Lie transfer factor

`OrdinaryInvarianceStatement` derives the two invariance properties used by
`OrdinaryChartsStatement` in the transfer argument for AGIKMS, *Local
Intertwining Relations and Co-tempered A-packets of Classical Groups*,
Appendix D.3.

Let $F$ be a characteristic-zero nonarchimedean local field and $K$ an
algebraic closure. Take affine group schemes $G,S,H$ locally of finite type
over $F$, an ordinary context $C$ through $S$, and ordinary Lie transfer data
$D$ satisfying `OrdinaryGeometry C D`.

* For any $y\in\mathfrak h(F)$, $x\in\mathfrak g(F)$ and $g\in G(F)$,
  the image relation holds for $(y,\operatorname{Ad}(g)x)$ if and only
  if it holds for $(y,x)$. This part uses only the diagram geometry.
* Let $P,Q$ be kernels on $G,H$ with the same unitary additive character.
  Assume `P.IsKernel` and `OrdinaryComparison K D P Q`. For every row $y$
  of $D$, every rational $v$ stably conjugate to $y$ over $K$, every $x$
  and every $g\in G(F)$,
  $$
  \Delta(v,\operatorname{Ad}(g)x)=\Delta(y,x).
  $$
  The equality includes the zero extension off the image relation.

The second assertion concerns a factor satisfying the ordinary kernel
comparison. It does not establish the comparison or determine its absolute
normalization.
