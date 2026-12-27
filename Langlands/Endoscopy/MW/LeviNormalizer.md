# The rational normalizer for elliptic Levi points

`Langlands.Endoscopy.MW.LeviNormalizerStatement` refines the rational
conjugacy in `LeviMatchStatement`. The source is Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.3 after (1),
p. 60, with the split-center criterion of I.1.14, p. 25 and the
centralizer description of I.3.1 (10), pp. 55–56.

Let $F$ have characteristic zero. Fix a twisted Levi $\widetilde M$ in a
connected reductive group $G$ with twist $\alpha$ of finite geometric outer
order. Use $j$ for the inclusion in twisted coordinates. Suppose $m$ is a
rational Levi point and $j(m)$ is strongly regular in the ambient space.
`LeviSpace.CentralSplitStabilizer` at $m$ means that every split subtorus
of $M$ fixed pointwise by the adjoint action at $m$ is central in $M$.
This is a condition on the point, independent of any endoscopic datum.

For a strongly regular elliptic point of the Levi over a local field,
I.1.14 gives $A_{M_m}=A_{\widetilde M}$, where $M_m$ denotes the connected
stabilizer. Every split subtorus of the stabilizer lies in its identity
component, which for a strongly regular point is a torus. It therefore
lies in $A_{M_m}$, hence in the center of $M$. This explains why the
split-torus hypothesis suffices for the elliptic application. No converse
to the implication in I.1.14 is used or asserted here.

Under this hypothesis, **every** $g\in G(F)$ taking $j(m)$ back into
$\widetilde M(F)$ by $g^{-1}j(m)g$ normalizes the twisted Levi as a
space on all test schemes. Indeed the transported split center is in the
ambient stabilizer, hence in $M$ by strong regularity. The hypothesis then
puts it in the original fixed split center. The resulting closed
self-embedding of that torus is an isomorphism. Its twisted centralizer
recovers the whole Levi space.

For an endoscopic chart inclusion $R$, aligned Weyl-compatible norm charts
$n,N$ with `Descends n`, and a fixed rational semisimple endoscopic Levi
point $\delta$, the second assertion is
$$
 D_N(R(\delta),j(m))\quad\Longleftrightarrow\quad
 \exists g\in N_{G(F)}(\widetilde M),\ p\in\widetilde M(F),\quad
 g^{-1}j(m)g=j(p),\qquad D_n(\delta,p).
$$
The chart and descent hypotheses are those of `LeviMatchStatement`. The
ambient strong regularity and split-torus assumptions apply to both sides.
