# Counting classes that admit an unramified representative

`inertiaCriterion` proves `InertiaCriterionStatement`, a criterion for the restriction step of Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), Lemma 8.2.4, printed p. 143.

If every class restricts trivially, `unramifiedComparison` identifies the two groups, so their orders agree. For the converse, choose a representative of each torsion twist. By `loopNorm` it lifts to a periodic element of finite cyclic norm one. Pull it back to the inertia invariants using the injective comparison map $j$. The norm is still one, so `cyclicCocycle` gives a locally constant cocycle trivial on inertia with this Frobenius value.

Assign the resulting cohomology class to the torsion twist. If two classes agree, the cochain witnessing equality is fixed by inertia because both cocycles are trivial there. Their values at Frobenius thus differ by a coboundary in the inertia invariants, with equal images in the twist coinvariants. This proves injectivity. Finiteness of the target and the assumed order bound now give surjectivity. Every locally constant cocycle is therefore cohomologous to one trivial on inertia, giving the claimed cochain on restriction.
