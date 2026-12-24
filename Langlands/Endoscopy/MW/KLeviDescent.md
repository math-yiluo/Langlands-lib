# Galois descent on the Levi components

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume 1, I.3.5, pp. 64–65, proof of (1), correct the comparison from
component $j$ to $i$ so that it preserves a parabolic pair. This module
works after projection into the ambient group. The correcting point $g$
may be any geometric group point matching both members of the pair.
Write $u_{ij}$ for the projection of the frame cocycle.

`KLeviSpace.Comparison` includes the geometric group map $e$ and shift
$s$ of `Restricts`. `KLeviDescentStatement` asserts existence of these
comparisons and of a unique locally constant cocycle $c$ of $M_i$ with
ambient image
$$g u_{ij}(\sigma)\sigma(g)^{-1}.$$
The descent formula for $e$ is conjugation by $c(\sigma)$ on every test.
The equation $s\theta_{M_i}(c(\sigma))=c(\sigma)\sigma(s)$ expresses
space descent and shows that the class in $H^1(\mathbb R,M_i)$ is fixed
by the twist.

For another correction $g'$ of the same comparison, the difference
$g'g^{-1}$ comes from a unique $m\in M_i(\overline{\mathbb R})$.
This $m$ simultaneously relates the cocycles by a coboundary and the
maps by ordinary and twisted conjugation. At a fixed base component,
two retained indices coincide exactly when their cocycles have the
same class. These are statements in $M_i$ itself. Lifting to the simply
connected cover and proving exhaustion of the required cohomology image
are separate steps in I.3.5.
