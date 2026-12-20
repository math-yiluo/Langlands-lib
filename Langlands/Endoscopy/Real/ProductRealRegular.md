# Density of regular compact Cartan coordinates

`Cartan.Torus` is the product of unit circles indexed by the compact
Cartan coordinates of `ProductRealCartan`. `coords` regards each circle
element as a complex unit. `Cartan.dense_regular` proves that the preimage
of `Regular` under this map is dense, with no restriction on the rank.

For each index there are two signed coordinate characters, evaluation
and its inverse. Evaluating at a tuple with one entry $-1$ distinguishes
different indices. To distinguish exponents at one index, `zpow_separate`
uses the surjectivity of every nonzero integral power on the circle.
If two powers were identical, the power given by their difference would
be constantly one and could never take the value $-1$.

`dense_neq` observes that the equalizer subgroup of distinct characters
of the torus has empty interior. Otherwise it would be open and hence
closed, contradicting connectedness. Since the signed coordinates are
continuous, their pairwise inequalities hold on a finite intersection of
open dense sets. `dense_signed` applies `dense_iInter_of_isOpen` to this
family.

`regular_of_injective` checks the root factors at every signed permutation
on that intersection. A coordinate and its inverse are distinct, so the
square cannot equal one. Two coordinates at different indices can neither
coincide nor be inverses, so all the remaining factors are nonzero. This
also gives the extra exclusion of inversion fixed points in type D used
in `Regular`.
