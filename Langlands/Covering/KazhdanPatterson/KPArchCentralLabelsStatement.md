# Joint central labels on the discrete spectrum of the rank-two cover

`Langlands.KazhdanPatterson.KPArchCentralLabelsStatement` concerns the rank-two cover at twist zero, with any Harish-Chandra class Lie group structure as specified on its pure archimedean subgroup. Fix a finite right invariant quotient measure and a pairwise orthogonal family of closed irreducible subrepresentations of the right regular action. There is a real labelling of submodules with two properties.

* It satisfies `KPTraceCoverData.TraceCentralLabels` for the family, giving weak adelic central eigenvalues on genuine discrete summands.
* For each central element $z$ of the complex enveloping algebra of the archimedean subgroup, there is a function $c_z$ of the real label. For every subfamily and every label $a$, take the closed sum of its genuine discrete summands with that label. For the continuous restricted action on this space, every Haar measure and every smooth compactly supported test $f$, the integrated action of the left regular enveloping translate by $z$ equals $c_z(a)$ times the integrated action of $f$.

This is an internal compatibility statement for two uses of central eigenvalues. The weak equations enter adelic trace estimates. The integrated equations are suited to the regularity theory for invariant distributions at infinity. Allowing arbitrary subfamilies includes the restriction to a prescribed group central character. The statement requires neither a canonical labelling nor separation of distinct labels by the archimedean centre alone.
