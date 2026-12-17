# Induction from inside the identity component

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, pp. 17–18, allows the parabolic to remain inside
the identity component. The following restriction formula is the two-coset
calculation needed in that case for Remark D.2.2, p. 182.

Let $H$ be open in a topological group $G$, with
$G=H\sqcup\epsilon H$ and $\epsilon^2=1$. Let $P\le H$ be given as a
subgroup of $G$, and $\sigma$ a complex representation of $P$. Write $I_G$
and $I_H$ for smooth induction with right translation from $P$ to $G$
and from $P\cap H$ to $H$. The inducing action on the intersection is
the pullback of $\sigma$ along the inclusion. For normalized induction
one takes $\sigma$ to include the twist by the normalizing character.

`SectionIntertwiner` is the space of $H$-intertwiners from $I_H$ to $I_G|_H$.
`TwoPieceInductionStatement` asserts that there is such a map $j$ given
by extension by zero (`ExtendsInductionByZero`) and satisfying
`RecoversSections`. The latter says the following two maps are inverse
in both orders, with $R$ denoting restriction to $H$.

$$
(f_0,f_1)\longmapsto jf_0+I_G(\epsilon)jf_1,\qquad
F\longmapsto (RF,R(I_G(\epsilon)F)).
$$

In particular the two translated inclusions account for the whole induced
space. The construction concerns smooth induced sections and places no
compactness assumption on the quotient. Compatibility of a specified
normalized intertwining operator with $j$ is a separate identity.
