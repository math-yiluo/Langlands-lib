# Maps of component sheaves and geometric labels

`EtaleFamilyComponentMapStatement` isolates the comparison used for
the map between the two Picard component sheaves in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §5.5,
pp. 98–99. The labels there are cocharacters and the pointwise maps
come from extension of structure group on individual curves.

Let \(X\) be a scheme, \(M\) an abelian group and \(N_x\subseteq N'_x\)
two systems of subgroups such that membership of each element of \(M\)
in either system is an open condition. Consider the two small étale
quotient sheaves given by these relations.

For each geometric point \(p\) take abelian groups \(A_p,B_p\)
and labelling maps \(q_p:M\to A_p\) and \(q'_p:M\to B_p\).
On each étale test specify two collections of component assignments
\(R,S\) at lifted geometric points. Assume `Realizes` for the two
quotients. Thus they admit identifications of their stalks with these
groups respecting the labels, under which sections correspond by
their germs exactly to assignments belonging étale locally to \(R,S\),
respectively. `Identifies` records this for a given system of stalk
isomorphisms.

Suppose \(i_p:A_p\to B_p\) are homomorphisms satisfying
\(i_p q_p=q'_p\). Then exactly one morphism of the quotient sheaves
satisfies `RealizesMap`. This means there are identifications as
above under which the morphism acts by \(i_p\) on stalks and takes
every section to the section with component values obtained by
applying \(i_p\) at each lift. Equivalently, the morphism is an
epimorphism commuting with the projections from the constant sheaf
of \(M\).
