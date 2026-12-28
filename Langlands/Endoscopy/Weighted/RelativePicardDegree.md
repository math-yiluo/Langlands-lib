# The relative degree sequence on geometric points

Let $P$ be a center presentation on the cocharacter lattice $Y$, with relations $H_L$ and projection $q\colon Y\to W$. Let $E$ be elliptic relations for $P$. Suppose the monodromy differences of $m$ generate precisely the equations $B$ of $E$. Write $p\colon Y\to A$ for projection to the cocharacter coinvariants and $\overline{H}$ for the saturation of $H$ in $Y$.

Suppose a commutative group scheme $G$ locally of finite type over $k$ is given with an isomorphism from its geometric component group to $A$. Write $c$ for the resulting component coordinate on $G(\bar k)$. In the Picard application this is the isomorphism `PicardFibre.componentEquiv` from unframed coordinates. The construction uses only this group and its component isomorphism.

## A quotient for each Levi

Since $B\subseteq H_\bot\subseteq\ker q$, the projection descends to a homomorphism `projected` on $A$. Define
\[
 P_L=\{z\in G(\bar k):c(z)\in p(\overline{H_L})\},\qquad S_L=q(\overline{H_L}).
\]
These are `RelativeDegree.points` and `CenterPresentation.saturatedImage`. On $P_L$ the homomorphism `value` sends $z$ with $c(z)=p(y)$ to $q(y)$. Its definition through `projected` makes it independent of $y$. Surjectivity follows by writing an element of $S_L$ as $q(y)$ with $y\in\overline{H_L}$ and lifting $p(y)$ through the component coordinate.

Write $G_0$ for `ToralMonodromy.degreeGroup`, the subgroup scheme cut out by the order of the kernel of integral degree. When $W$ is a rational vector space, `injective`, `exact_at_points` and `surjective` give the exact sequence
\[
 1\longrightarrow G_0(\bar k)\longrightarrow P_L\longrightarrow S_L\longrightarrow 0.
\]
Indeed `degree_zero_iff` shows that $p(y)$ has zero integral degree exactly when $y\in\overline{H_\bot}$. In one direction the order of the degree kernel kills $p(y)$, so a positive multiple of $y$ lies in $B$. In the other direction a multiple in $B$ kills the integral degree, whose target is torsion free. Here $\overline B=\overline{H_\bot}$ by ellipticity. In particular $G_0(\bar k)$ maps into $P_L$. Its injection is induced by the inclusion of the power subgroup. For $y\in\overline{H_L}$ the equality
\[
 \ker q\cap\overline{H_L}=\overline{H_\bot}
\]
from `ker_inf_saturation` identifies this image with the kernel of `value`.

## Actions and Frobenius

Given an additive isomorphism from $S_L$ to the lattice used for heights, an equivariant embedding of the two point sets and the translation law for heights, `restriction` now gives the hypotheses on groups and actions of `DegreeFibre.Restriction`.

Over a finite field, if geometric Frobenius fixes the component projection then it preserves $P_L$. The restricted automorphism `frobenius` preserves `value` by the formula through the component coordinate. It also intertwines the inclusion of $G_0(\bar k)$ by naturality of the inclusion on geometric points. These calculations apply before imposing any truncation on the acted-on spaces.
