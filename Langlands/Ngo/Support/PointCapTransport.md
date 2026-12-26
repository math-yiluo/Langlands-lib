# Transport of action trace generators at a point

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2, p. 117, constructs the cap product by the trace along the action and the Künneth isomorphism. `PointCapTransportStatement` is a formal consequence of the description of individual generators in `RealizesActionTrace`. It separates a comparison of cap morphisms from the calculation of the normalized integral.

Let $K$ have positive characteristic different from the prime $\ell$, and let a proper group scheme $G$ act on a proper $K$-scheme $M$ by $a$. Fix $d\in\mathbf N$. Consider two morphisms of bounded constructible complexes over the point,
$$
c:H\otimes A\to A,\qquad c':H'\otimes A'\to A'.
$$
Suppose $l:H'\to H$ and an isomorphism $i:A\simeq A'$ satisfy
$$
i\circ c\circ(l\otimes 1_A)=c'\circ(1_{H'}\otimes i).
$$
If $c'$ realizes the action trace for $(d,a)$, then $c$ realizes it for the same pair. Indeed, compose the comparison on $A'$ with $i$ and send each representing class $\alpha':\mathbf 1[1]\to H'$ to $l\circ\alpha'$. Naturality of the shift isomorphisms transports the identity in every degree. This preserves the product scheme, the Tate trivialization and the integral along the action. The result requires no inverse to $l$ and assumes the intertwining square.
