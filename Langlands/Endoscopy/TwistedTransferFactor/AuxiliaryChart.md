# The auxiliary exact sequence in a common norm chart

`AuxiliaryChartStatement` gives the short exact sequence $1\to Z_1\to S_1\to S\to 1$ on geometric points with Galois action for two auxiliary tori in a common norm chart over a field of characteristic zero. It requires that the target roots pull back into the source root lattice. Under these hypotheses the two norms satisfy `CompatibleCenters`.

Use a single z-extension $H_1\to H$ with kernel $Z_1$, a single derived cover for $G$ and a single source automorphism. Each [auxiliary torus](AuxiliaryTorus.md) has a source maximal torus $T$ with inclusion $i$ and a norm $n:T\to H$ including the embedding into the endoscopic group. In `AuxiliaryTorus.InChart`, over the algebraic closure there must be an isomorphism $e:T\simeq T_0$ to the pinned source torus and elements $x,y$ satisfying
$$\operatorname{Int}(x)\circ i=i_0\circ e,\qquad
\operatorname{Int}(y)\circ n=j_0\circ\xi\circ e,$$
where $i_0,j_0$ are the chart inclusions and $\xi$ the chart quotient. The two auxiliary tori can use different isomorphisms and conjugating elements. No existence of these identifications for arbitrary torus data is asserted.

The [root lattice hypothesis](CentralNorm.md) allows one to compare the norms on the centre, where the conjugations disappear. The [central lift criterion](CentralLift.md) then gives compatibility. For the [relative quotients](AuxiliaryQuotient.md), the forgetful map is equivariant and surjective. There is a unique equivariant injection of $Z_1$ with the [insertion property](AuxiliaryExact.md) and image the kernel of that map. All these assertions concern groups of geometric points.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 pp. 27–29 for the common torus identification and root pullbacks, §4.4 pp. 41–42 for the relative quotient, the pullback torus and the sequence with kernel $Z_1$. The two conjugation equations isolate the geometric input to the comparison of centres.
