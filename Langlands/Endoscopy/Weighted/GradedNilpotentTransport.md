# Transport of the graded orbit to a maximal split torus

`GradedNilpotent.raising_of_associated` derives
`GradedNilpotentRaisingStatement` from `GradedAssociatedCocharacterStatement`.
This is the passage from the bracket calculation to the orbit and choice
of coordinates in Waldspurger, *Endoscopie et changement de caractéristique*,
Lemmes 2.9.2 and 2.10.2 (pp. 26–28).

Write $G_0=C^\circ$ for the connected fixed group, $\iota:G_0\to G$
for its inclusion and $X$ for the nilpotent vector in grade $r$. Take
the cocharacter $\chi$ of $G_0$ supplied by the hypothesis.
`grade_stable` and `grade_graded` show that the grade is stable under
$G_0(k)$ and is a sum of its intersections with the weight spaces for
$\iota\circ\chi$. These facts and the bracket hypothesis allow
`RationalLie.triangularOrbit_of_graded` to raise $X$ by any vector
in this grade of weights at least three.

Use `exists_innerIso_comp_eq_cocharacter` and
`smoothMaximalSplitTorusConjugacy` to find $g\in G_0(k)$ conjugating
$\chi$ into the prescribed maximal split torus. Write
$t=\iota(g)$ and use the adjoint action on Lie vectors. Naturality
of the inner automorphism identifies the new cocharacter in $G$ with
the conjugate of $\iota\circ\chi$ by $t$. The differential of conjugation
by a rational point is its adjoint action, as the constant point at the
coefficient algebra $k$ agrees with the section read as a coefficient
point. Functoriality of Lie weights now gives weight two for $tX$.
The inverse differential transports every weight space back, and the
image of a sum of submodules is the sum of their images. Thus for a
perturbation $Z$ in the new coordinates, $t^{-1}Z$ has weights at
least three in the original coordinates and still belongs to grade $r$.

Choose $u\in G_0(k)$ from the triangular orbit result so that
$\iota(u)X=X+t^{-1}Z$. The element $gug^{-1}$ then sends $tX$ to
$tX+Z$, by the group action law and linearity.
