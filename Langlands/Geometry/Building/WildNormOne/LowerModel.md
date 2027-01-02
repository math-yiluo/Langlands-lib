# First congruence of the lower connected model

Assume $F$ is a nonarchimedean local field of characteristic two containing
$\mathbf F_4$. Let $a$ be the image of a uniformizer of $F$ in $K=F^{\rm nr}$.
For a Galois quartic $D/K$ with `IsQuartic K D a v`, let $T$ be the
norm-one torus. Given the affineness and torus hypotheses,
`LowerModelStatement` asserts that every point $y$ of the first congruence
subgroup of `connectedNeronModel` has
$(\operatorname{coord}(y)-1)/a$ integral over `fixedFieldIntegers F`.
In field coordinates this says $\operatorname{coord}(y)\in 1+a\mathcal O_D$.

This is one of the two generator estimates in the lower-group calculation of
`notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md`. The inclusion
into the Weil torus sends integral sections to units of $D$ since they have
norm one. On a smooth affine model the coordinates relative to an integral
basis then extend over the integers. Reducing these coordinates at the
identity gives the stated congruence. The estimate only uses the direction
from model congruence to coordinate congruence.

The model and shallow generators come from Kaletha–Prasad, *Bruhat–Tits
Theory* (2023), Proposition B.8.4 and Definition B.10.8(2), with the
correction of 1 November 2024, p. 50.
