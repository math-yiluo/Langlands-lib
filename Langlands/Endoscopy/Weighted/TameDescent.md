# Descent by the size of an inertia orbit

Let $F$ be a nonarchimedean local field with residue field identified
with a finite field $k$ of characteristic $p$. In a separable closure
write $I$ for absolute inertia and $F^{\rm nr}$ for its fixed field.
A `TameFrame` specifies compatible roots $\pi_e$ of a uniformizer for
all $e$ prime to $p$.

`TameDescentStatement` says that for every $x\in F^{\rm sep}$,
$$
p\nmid |I\cdot x|\quad\Longrightarrow\quad
x\in F^{\rm nr}(\pi_e\mid p\nmid e).
$$
Here one counts distinct images of $x$. No Galois assumption on
$F^{\rm nr}(x)/F^{\rm nr}$ is made.

This is the elementwise criterion suggested by the description of
the maximal tame extension as a union of single-root extensions in
Waldspurger, *Endoscopie et changement de caractéristique*, §1.3,
preprint p. 7. The orbit size is the degree over the unramified
field. Prime-to-$p$ degree over this henselian discretely valued field
with algebraically closed residue field is the case needed to pass
from separable toral coordinates to the tame parameters of
*Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées*, §7.1, pp. 1810–1811.
