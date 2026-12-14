# Finite tests with smoothing on the canonical quotient

Fix a finite set $V$ of finite places, continuous isomorphisms of the two models of the completions with continuous inverses, and Haar measures for the integrations. On the full canonical quotient of the general linear group, `kpAmbientTestProduct` is the product of the integrated local tests at $V$. `kpAmbientTest` composes that product on the right with `kpAmbientArchSquare`, the smooth correlation compressed by the spherical projection. This is a family of bounded operators constructed for use in the ordinary discrete trace.

The local actions are continuous on each vector by continuity of the global orbit and the place maps. At each place the inclusion of a cuspidal closure intertwines the integrated actions by commuting the inclusion through the Bochner integral of the weighted orbit. Induction on the ordered list of places gives the same identity for the product. Translations outside $V$ commute with this product by commutation at distinct places. Thus the product preserves the outside spherical invariance supplied by the left projection in `kpAmbientArchSquare`.

For a cuspidal realization trivial on the split centre, the product identity and `kpAmbientArchSquare_subtype` give the compression formula

$$B(\varphi,f)|_P = T_P(f)\, Q_P A_P(\operatorname{correlation}(\varphi)) Q_P,$$

where $P$ is the cuspidal closure, $T_P$ the finite product, $Q_P$ the joint spherical projection and $A_P$ the integrated archimedean action. By `KPLinearArchSquare` this compression is trace class for every test. When $Q_P$ is nonzero some choice of $\varphi,f$ gives nonzero trace on $P$. Trace class on the full discrete spectrum is a separate issue.
