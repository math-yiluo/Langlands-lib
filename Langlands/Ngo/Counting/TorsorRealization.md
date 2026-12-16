# Realizing twisted points and descending arrows

`TorsorRealizationStatement` states the effective descent step in the quotient
description used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§8.1, pp. 136–137 and 138–140. It is a derived assertion, stated here without
proof. The group scheme $G$ is commutative, $G$ and the scheme $X$ on which it
acts are locally of finite type over a finite field $k$, and the discrete
module $G(\bar k)$ is equipped with its smooth representation instance.

* Every $m\in X(\bar k)$ and continuous one-cocycle $z$ satisfying
  $z(g)g(m)=m$ for every Galois element $g$ arise from an fppf sheaf torsor
  with an equivariant map to $X$ and a choice of geometric section $x$.
  Its image is exactly $m$, and $z(g)g(x)=x$.
* Given two quotient objects $A,B$ and geometric sections $x,y$, the label
  `sectionLabel` of an arrow $f:A\to B$ is determined by $h f(x)=y$.
  This labels the arrows bijectively by those $h\in G(\bar k)$ satisfying
  $$h m_x=m_y,\qquad z_y(g)=h z_x(g)g(h)^{-1}\quad\text{for every }g.$$

Continuity of a cocycle into a discrete group and compactness give finite
Galois data after enlarging the field of definition of the point. In the
trivialization with distinguished section $x$, the descent action sends
$t x$ to $g(t)z(g)^{-1}x$. The point equation ensures that the map to $X$
respects this action. The two label equations express exactly that the local
isomorphism $x\mapsto h^{-1}y$ respects the maps and the descent actions.
Both constructions take place in sheaves, without an affineness assumption.
