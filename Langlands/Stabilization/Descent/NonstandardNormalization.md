# Normalizing the least root scale in the nonstandard comparison

`NonstandardNormalizationStatement` treats the positive scalar part of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.5.6–8, pp. 699–704. The comparison on p. 699 uses the product of the
local nilpotent identifications (5). The lemma on p. 700 changes the map
$j_*$ to $qj_*$, with $q$ a rational unit outside $V$. We fix the two
chambers and hence take $q>0$, as in vol. 1, III.6.1, p. 376. This is the
comparison of VI.5.6, as is clear from the two displayed stable evaluations
on p. 700, despite the reference to 5.5 in the lemma.

## Choice of scalar

Fix a presentation `R` for a triple $T$ over a number field at a good finite
set $V$. In particular, every rational root factor $b(i)$ is a unit away
from $V$. A `Presentation.Rescaling` gives $q$, the new global and local
triples, the `Scaled` equations and specialization with the same two group
identifications as the charts. It has `Normalized` if the least value of
$q b(i)$ on the roots of the second group is one. For an empty root system
we impose $q=1$. Such a rescaling exists and its scalar is unique.

This minimum convention is a derived choice. In each of the elementary
patterns on p. 376 the factors are one, or one and two, or one and three.
The minimum works for any nonempty set of roots, without a classification
of the factors. Choosing a single scalar here does not perform a product
decomposition or change the groups by isomorphism.

## Comparison and induction

Every rescaling preserves goodness of $V$ and the induction parameter
$N(T)$. Use the original Haar coordinates on both sides. Suppose the
centralizer and orbit dimensions on the second regular locus have common
values $k,m$ at all places of $V$. Supply `RowsExist`, meaning `Local.Data`
for the new triples, including coverage and convergence of measured rows.
Then the two source orbital kernels coincide place by place. In particular,
for any function on source families, `FiniteSlices` is equivalent for the
two systems of rows.

Both directions of local transfer and the common nilpotent parameters
for the new triples follow from the original local data.
Thus the original groups, Haar measures and charts give a
presentation `rebuild` for the new map. For the remaining conclusions assume
`Geometric` on the second group. It specifies paired tests, lower stability,
transfer at $q^{-1}$, the two geometric expansions and the exponential
extensions in `NonstandardStableScaleStatement`. The inverse appears
because the change of the second test is $g(Y)\mapsto g(q^{-1}Y)$, before
MW invert the scalar on p. 700.

Under these hypotheses `Presentation.Conclusion` holds for one presentation
if and only if it holds for the other. This includes correspondence of the
realizing tensors, uniqueness, finite slices and the equality on germ pairs.
In particular, take a family `M` satisfying the strict hypothesis for all
triples with smaller $N$, at all good sets over all number fields. Then
`AuxiliaryData` on the new presentation suffices for the original conclusion.
These are the auxiliary twisted calculation and optional enlargement in
VII.9.6–7, pp. 930–932, with the rank convention of VI.5.8, pp. 703–704.
The statement leaves those inputs, the rescaled rows, the
dimension hypotheses and the geometric hypotheses explicit.
