# Integral translates at a finite unramified stage

The order-two calculation in Halleck-Dubé, Lemma 16.21, pp. 159–160,
uses one exceptional pair of roots. This module derives a description
of the support before taking Galois fixed points.

`LocalLevi.ToralModel.PoleTarget` records the hypotheses on the
geometric point $m$ taking a rational Lie element $x$ to a toral
position with parameter $Z$. The parameter is regular, the translate
is in the geometric lattice, the Lie discriminant of $x$ has order two,
and the value of the chosen root has valuation at least one.

Let $Q$ be a finite unramified stage covering the pinning quotient
and splitting the torus. Suppose $m$ comes from $g$ over $Q$ and set
$z=\operatorname{Ad}(g)x_Q$. For an integral Levi, root maps with
unit parameters and a fixed integral root lift, `PoleTarget.stage_support`
gives the equivalence

$$
\operatorname{Ad}(w^{-1})z\in\mathfrak m(\mathcal O_Q)
\quad\Longleftrightarrow\quad
w\in\bigcup_{a\in T(Q),\ k\in k_Q}
a\,u(\operatorname{poleLift}(k))\,M(\mathcal O_Q).
$$

Here $T(Q)$ denotes the image under the pinned inclusion and $u$
is the descended upper root coordinate. The equivalence concerns
membership only.

`RationalLie.stage_order` uses conjugation invariance, compatibility of
the discriminant with the Lie algebra comparison and scalar extension,
and preservation of order in an unramified extension. Base change of
the maximal torus and the centralizer of the regular diagonalization
give the split toral target. The tower comparison for Lie lattices
gives integrality of $z$. Finally `exists_toralPoleLine` constructs the
pole line and `ToralPoleLine.mem_iff` applies to the reductive model
obtained by base change to the stage.
