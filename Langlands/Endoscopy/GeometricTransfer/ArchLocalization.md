# Geometric distributions on topological orbital quotients

This is the continuous dual and localization argument of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.5.2 (1)–(2),
pp. 120–122, in a form shared by invariant and stable quotients. For the stable
and auxiliary versions see I.5.5 (1), p. 130, I.5.6, pp. 131–133 and I.2.4,
pp. 34–35. The two applications of transposition are the operations in
I.5.7 (2), p. 134 and I.5.9, pp. 138–140, in fixed Haar coordinates.

## Quotients and support

`ArchOrbital` equips a family of linear orbital evaluations with a complex
topological vector space of tests and a linear realization as functions on a
topological space $X$. The orbital quotient `Q` by the joint kernel has the
quotient topology. Its projection is continuous, open and surjective. This
uses the quotient description from I.5.2 (1). The equality of that topology
with the topology given by derivatives on tori is a separate analytic result.

`away S` consists of functions whose closed support misses $S$. Thus the
function vanishes in a neighborhood of each point of $S$. `supported S`
consists of **continuous** linear functionals on the orbital quotient that
kill projections of these tests. It is increasing in $S$ and zero for the
empty set. `geometric` takes the union of the supported spaces for finite
unions of prescribed orbits. Here support always means the preceding
test condition, even for a union that is not closed. Addition uses the union
of two finite index sets. For auxiliary tests the orbits can be pulled back
from downstairs. To impose a condition on semisimple parts, use their
inverse image $S$ and intersect with `supported S`, giving `geomAt`. If $S$
is covered by finitely many orbits, `geomAt_eq` removes the redundant
finite orbit condition.

`germKernel S` closes the image of `away S` in `Q`, and `Local S` is the
quotient by this closed subspace. Because a continuous complex functional
has closed kernel, annihilating the image is equivalent to annihilating its
closure. Continuous quotient lifting and precomposition with the quotient
map are inverse by surjectivity. This gives the linear equivalence
`supportedEquiv` from the continuous dual of `Local S` onto `supported S`.

## Identifying germs and transporting distributions

`Cutoffs S L` requires two properties for a filter $L$ of regular indices.
Tests supported off $S$ must have eventually zero evaluations. Also, for
any $U\in L$ there must be a test multiplier equal to one near each point of
$S$ whose effect on orbital evaluations is multiplication by a function
supported in $U$. For a class vanishing along $L$, take $U$ to be its zero
set on the regular indices. Subtract the multiplied test from a representative.
The difference is supported off $S$ and has unchanged orbital evaluations.
Thus `Cutoffs.map_away` identifies the image **before closure** with
`Weighted.OrbitalGerm.vanishing`, and `Cutoffs.germKernel_eq` identifies the
closures.

A continuous linear map preserving vanishing along the respective filters
carries one closed kernel into the other by closed preimage.
`localMap` descends it and `transpose` pulls supported functionals back.
`transpose_local` shows that this agrees with pullback on the local duals.
`transposeGeom` also restricts to `geomAt` when the source support has a
finite orbit cover.

* For `transferGeom` the map must satisfy the regular transfer equations.
  `RowsNear` places all nonzero terms of each sufficiently near matching row
  inside any given source neighborhood. The lemma `RowsNear.transfer_vanishing`
  then uses `Detects` to pass from vanishing on the strongly ambient-regular
  locus to vanishing along the target filter.
* For Levi restriction, `Cutoffs.restrict_kernel` uses agreement of each
  sufficiently near evaluation in a detecting locus with a scalar multiple
  of a nearby ambient evaluation. Its transpose therefore has the support
  required for induction.

These deductions require the stated continuity, cutoff and regular-locus
hypotheses. They do not construct the analytic transfer or restriction maps.
