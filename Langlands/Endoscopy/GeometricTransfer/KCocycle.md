# Centralizer cocycles for the disjoint union of real components

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, pp. 91–92, takes representatives of rational orbits over all components of a real K-space in the strongly regular case. This module derives a description at the level of points and cocycles directly from the frame of I.1.11. It works in the **geometric conjugacy class** of a fixed rational point $p$ in component $i$. No identification of geometric and stable conjugacy at singular points is used.

Let $x$ be the geometric point of $p$ in its own rational chart. `CentralCocycle` consists of a function $z$ on the absolute Galois group of the reals with values in the full twisted centralizer of $x$, subject to the condition

$$z_\sigma = g^{-1}\pi(c_\sigma)\sigma(g)$$

for some cocycle $c$ in the simply connected cover and some geometric $g$ in $G_i$. Here $\pi$ includes the projection from the derived group to $G_i$. The witness $g$ can be any element of $G_i(\overline{\mathbb R})$. The cocycle identity for $z$ is a consequence. Local constancy follows from discreteness of the absolute Galois group, using finiteness of the algebraic closure over the reals.

## Recovering a real point

`central_iff` says that the corrected value $g^{-1}a\sigma(g)$ centralizes $x$ exactly when $y=gx\theta_i(g)^{-1}$ satisfies $a\sigma(y)\theta_i(a)^{-1}=y$. Apply this to $a=\pi(c_\sigma)$. The point $y$ witnesses that the class of $\pi(c)$ is fixed by the twist, so the frame enumeration gives a component $j$ and a change of conjugator. Thus `component` writes $z$ as

$$z_\sigma = h^{-1}u_{ij}(\sigma)\sigma(h)$$

with $u_{ij}$ the projected frame cocycle. `cocycle` now follows from the frame cocycle equation. Applying `central_iff` again and `KFrame.descend_space` gives a point $q$ in component $j$ with chart image $hx\theta_i(h)^{-1}$. The two identities for $h$ define `Represents`. This proves `exists_point`.

Conversely, for any $q$ geometrically conjugate to $p$, take a geometric conjugator $h$ and form the displayed cocycle with $j$ the component of $q$. Descent of the chart image of $q$ gives the centralizer condition, and the frame supplies the required simply connected cocycle. `exists_iff` characterizes the geometric conjugacy class by existence of a representing cocycle.
