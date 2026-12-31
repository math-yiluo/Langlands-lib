# The diagram quotient on two fixed Levi centers

`InvariantCut.Diagram.restricted` constructs the character data for
`RestrictedCharacters` on a pair of invariant cuts from a diagram of
based root data. This is a derived use of the integral torus maps of
`DiagramTorus`, the table in `DiagramRootScale` and the first root
formula of `DiagramCenters`. The application is the norm pullback for
central shifts in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.4.1, pp. 300–301 and II.4.4–8,
pp. 303–309.

## Lattice maps

Write $\pi$ for the quotient on cocharacters and $n$ for its given
positive period. `DiagramTorusMaps.pull` is the transpose of $\pi$ under
the perfect pairings. `back` transposes the map out of the quotient
provided by `DiagramCentersProof.exists_normFactor`. Composing `back`
after `pull` gives multiplication by $n$, by surjectivity of $\pi$ and
`pi_diagramNorm`. In the other order the result is the sum of the first
$n$ inverse weight iterates. The inverse occurs because `diagramTwist`
is the inverse coweight equivalence. `iterate_pair` checks the convention
by evaluating on each cocharacter.

Assume that the source action includes the diagram twist as $\sigma(g)$,
and that a target weight vanishes on the target flat if and only if its
pullback vanishes on the source flat. All inverse iterates have the same
restriction by evaluation on fixed cocharacters. Hence the orbit sum
of length $d$ restricts to $d$ times the original restriction. This and
the vanishing equivalence show that both maps descend to the image
lattices. In the chosen bases `matrix` records the images of the target
basis elements as rows. For each target index $j$, pair each forward row
with column $j$ of the reverse matrix. The result on row $k$ is $n$ if
$k=j$ and zero otherwise. This proves
`matrix_lifts` integrally, even when $n$ is larger than the least period.

## Root formulas

The root data in `DiagramAmbient` have index and lattice types in `Type`.
Assume that each length in the root table equals the least period of the
indicated ambient root index. `pull_root` uses `DiagramAmbient.first`
before projection. `matrix_root` restricts the result and replaces the
length times the label by `restrictedNorm`. The product of
`secondRootFactor` and `normFactor` is two for `typeTwoPlus` and
`typeTwoMinus` and one for `typeOne` and `typeThree`. In the last case
the table uses the indicated summand. `matrix_norms` covers every
nonzero target label via the bijection `firstIndex`.

The constructor uses the root set hypotheses for the two ambient fixed
spaces and `SmallRootCoordinates` on the source to supply the coefficient
table. Zero is excluded by the definition of the target family.
`restricted_card` counts all absolute source roots. The alignment of the
cuts, the period identifications and the source coordinate bound are
inputs to this construction.
