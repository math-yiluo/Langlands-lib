# From an adjacent alcove to a descent

The argument combines `FacetHeckeAdjacent` and `FacetHeckeReflection`
with the panel subgroup and strict noncontainment of adjacent alcove
fixers in `FacetAlcovePanel` and `FacetAlcoveStrict`. The statements with
suffix `of_bruhat` take the Iwahori Bruhat and lift formulas as hypotheses.
`alcoveStep` applies `alcoveStep_of_bruhat` to `iwahoriBruhat` and
`iwahoriWeylLift`. The theorem `Inherited.exists_alcove_step` gives the
result for a particular inherited chart and regular target point.

Suppose a single wall \(H\) separates \(c,y\). Choose an element of the
fixer at \(y\) outside the fixer at \(c\), and use the Bruhat formula to
write it in a double coset of a lifted motion. The panel subgroup contains
both fixers, so it also contains the lift. Its defining property forces
the motion to fix \(H\) pointwise. A lift of the identity belongs to the
base fixer, hence the motion is nontrivial.

This motion is an involution exchanging the sides of \(H\). The segment
from \(c\) to its meeting point with \(H\) on \([c,y]\) meets only \(H\),
and the same holds for its image. Consequently the motion has length one.
For any regular target \(p\) separated from \(c\), choose such an adjacent
wall among the separating walls. Reflecting \(p\) reduces the number of
separating walls by exactly one by the symmetric difference rule.
Applying this step to \(p=n^{-1}c\) and using invariance of length under
inversion gives a right descent for every \(n\) of positive length.
