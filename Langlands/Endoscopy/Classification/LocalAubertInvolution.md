# The connected dual on packet labels

This module gives a criterion for recognizing the dual attached to a rational chart and proves that the map on irreducible labels is an involution. It is an internal consequence of rational Aubert duality for use with the endoscopic factors of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §5.4, pp. 102–103.

Let $D$ be a connected rational chart over a nonarchimedean local field, with point group $G(k)$ and topological isomorphism $e:G(k)\to L$. Suppose the distinguished subgroup of $L$ is all of $L$. For an irreducible admissible label $\pi$, denote the pullback of its packet representative by $V_\pi$ and its exact finite-length class by $c(\pi)$.

## Recognizing the label

`PointSeries` says that $V_\pi$ belongs to the cuspidal series of a standard Levi $M_I$. In `pointSeries_support`, the chosen support on the rational group gives a cuspidal representation of $M_I$ and a subquotient of its normalized induction. Composing the isomorphism to this subquotient with the isomorphism from $V_\pi$ to the rational model proves the assertion on the literal pullback.

With $A$ the canonical unadjusted alternating operator, `atGroup_dual_iff` proves
$$
 \pi^\sharp=\sigma \quad\Longleftrightarrow\quad
 \exists I,\quad V_\pi\text{ belongs to the series of }M_I
 \quad\text{and}\quad A c(\pi)=(-1)^{|I|}c(\sigma).
$$
The forward direction uses the chosen support and the exact class formula. In the converse direction compare the two signed classes. An irreducible class cannot equal the negative of another irreducible class. Equality with the same sign gives an isomorphism of the pullbacks. Pulling back again along $e^{-1}$ and using the two natural isomorphisms identifies the original labels.

## Involutivity

Apply the class formula twice. Since $A^2=1$, the class of the double dual equals $c(\pi)$ up to sign. The same separation argument gives $(\pi^\sharp)^\sharp=\pi$. For a packet table equipped with `Operators`, `dual_involutive` and `dual_surjective` specialize this to every group whose kind differs from `evenO`. Neither assertion treats the full even orthogonal case.
