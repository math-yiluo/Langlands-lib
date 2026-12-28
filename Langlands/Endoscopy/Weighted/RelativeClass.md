# Descent of the relative determinant to the class space

This is a derived criterion for the relative discriminant in the
equisingular comparison of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.2, pp. 185–186 and II.4.5, pp. 304–305.

## A presentation by rational points

Fix an automorphism $\theta$ of $G$ and a cocharacter $\chi$ defining the
Levi $M=Z_G(\chi)$. A `ClassChart` consists of a continuous map $j$ from a
topological space $X$ into the rational chart for the twist, a quotient map
$\pi:X\to Y$ given as a parameter, and specialization data. The automorphisms
$\operatorname{Int}(j(x))\theta$ must fix $\chi$. For each $x$ the data
specify $s(x)\in X$ such that $j(s(x))$ is twisted semisimple and belongs
to the **topological** closure of the rational twisted $M$-orbit of $j(x)$.
If $\pi x=\pi y$, the two specializations must be conjugate by a geometric
point whose inner automorphism fixes the pulled-back cocharacter. These
are hypotheses on a presentation. The definition does not require
continuity of the choice $s$ or a single rational orbit over each label.

## Descent and normalization

The relative function of `RelativeFunction` is constant on the rational
orbit and continuous, hence takes the same value at $j(x)$ and $j(s(x))$.
For two specializations over one label, the formula `adjointAt_conj` over
the algebraic closure gives an intertwiner of the extended automorphisms.
The determinant comparison in `RelativeBaseChange` gives equality in the
original field. Consequently `ClassChart.value` is independent of the
chosen lift of a label. Its continuity follows by the quotient topology.

In characteristic zero the value is nonzero precisely when the original
point is equisingular. The same nonzero value is the determinant of one
minus the transverse action at the specialization. `blocks` identifies
the normalized ambient discriminant **at the specialization** with the
factor for the product of the zero weight and transverse actions there.
It uses the two determinant product formulas before taking the square
root of the residue-normalized absolute value. For a connected reductive
group and a twist of finite geometric outer order, the ambient factor
at a twisted semisimple point is nonzero by
`TwistedSemisimple.sqrtDiscriminant_ne_zero`. The product formula thus
implies `levi_ne_zero` on the equisingular locus. This step avoids using
the discriminant modulo the fixed vectors of a nonsemisimple point for
the normalization of its orbit.
