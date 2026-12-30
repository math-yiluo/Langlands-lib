# Rationality of a twisted orbit with maximal torus stabilizer

`ToralOrbitStatement` is a rationality criterion for use in the argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.9, p. 13. It isolates the step of realizing a Weyl cocycle in a
quasi-split group, expressed directly in terms of the twisted orbit.

Let $F$ have characteristic zero, $K=\overline F$, and let $G$ be
quasi-split with affine, locally finite type structure map. Fix an
$F$-automorphism $\alpha$ and write $a^x=x^{-1}a\alpha(x)$ for the twisted
action on $G(K)$. Assume that the full stabilizer of $a$ on $K$-points
is the image of the points of a maximal torus of $G_K$, and that for
each $\sigma\in\mathrm{Gal}(K/F)$ some $x$ satisfies $a^x=\sigma(a)$.
Then some $a^x$ is the scalar extension of a point of $G(F)$.

The hypothesis on the stabilizer is an equality of subgroups of $G(K)$.
The given torus needs no descent data. The statement uses small fields
and group schemes as in `Weighted.DiagramWeylRealizationStatement`.
