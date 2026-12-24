# Rational unipotent indices on a component

For the descent of Arthur, *A stable trace formula II. Global descent
formulas*, §1, (1.4), fix a global component $l$ of the descendant $H$.
The rational classes entering the unipotent part of *A stable trace
formula I. General expansions*, §2, (2.4) and (2.6), retain only the
conjugacy class of the unipotent factor at $S$ after fixing the rational
semisimple coordinate. `UnipotentIndices H S l` consists of precisely
the full $H_l(F_S)$-conjugacy classes meeting the rational unipotent
locus in this component. `mem_iff` identifies the set with the fibre of
`GlobalKGroup.rationalUnipotentLabels` at $l$.

Suppose finite representatives of the unipotent classes are given in
each local component at each place of $S$. Localize a rational point,
using `Component.Unipotent.localize`, and choose a representative and
conjugator at every place. Their tuples give a conjugacy in the full
product. Thus the set of indices lies in the image of a finite product,
which proves `finite`.

`rep` chooses one rational unipotent point of each class. `eq_iff` and
`covers` express uniqueness of the index and exhaustion of the rational
unipotent locus up to conjugacy at $S$. Given compact containment as in
`UnipotentBoundedStatement` and inclusion of the infinite places in $S$,
`orbit` gives the corresponding rational orbit with semisimple part $1$.
Its orbital index belongs to `ΓunipAt` for the localization of $l$, by
computing the semisimple support of that orbit.
