# Cancellation of the dilation factors in the Lie discriminant

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VI.5.7, p. 700, use the product formula when changing the toral correspondence by a rational scalar. `NonstandardModulusStatement` isolates the calculation with the absolute values used in `Local.Orbit.value`.

Let $F$ be a number field, let $V$ be a finite set of places containing all infinite places, and let $q$ be a nonzero rational number. At each finite place outside $V$, require its image to lie in the unit group of the local integer ring (`IsScaleUnit`). Then

$$
\prod_{v\in V}|q|_v = 1,\qquad \prod_{v\in V}|q^d|_v=1\quad(d\in\mathbb N).
$$

For a Lie element $X_v$ in each of the local pinned groups, `orbitDimension` is the dimension of the Lie algebra modulo the kernel of $\operatorname{ad} X_v$. On this quotient take the determinant of the induced adjoint endomorphism. `orbitFactor` is the square root of its local absolute value. If these quotient dimensions have a common value $d$, then

$$
\prod_{v\in V} \operatorname{orbitFactor}(qX_v)
 = \prod_{v\in V} \operatorname{orbitFactor}(X_v).
$$

The common dimension makes explicit why the same power of the scalar occurs at every place. The assertion concerns the determinant factors alone. Comparisons of centralizer measures and of test functions under homothety require additional arguments.
