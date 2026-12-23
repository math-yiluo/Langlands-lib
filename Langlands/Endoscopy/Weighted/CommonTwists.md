# One Lie class index set for all integral twists

In *À propos du lemme fondamental pondéré tordu*, §5.4 (2)–(4),
pp. 153–154, Waldspurger uses representatives from a smaller Levi at
every surviving twist. `CommonTwists` keeps the two pinned groups of
that Levi, the restricted shift and its elliptic face, the two shifted
classes, and a single rational vector in the smaller one. It also keeps
the chosen twist representatives and the corrected integral embeddings,
with the torus transport and orbit comparison for these embeddings.

`exists_of_matching` is conditional on `DiagramCommonClassesStatement`.
It applies that statement to the matching parameter with the group bound,
the quasi-split hypothesis, rational chambers on the two larger groups
and basedness of the shift. The common representative assertion gives a
nonempty smaller shifted class. Choose the vector there once. The row
enumeration provides integrally positioned twists and a numbering of the
survivors. At each survivor choose an integral correction and specialize
the transport assertion at the fixed vector.

`Classes` is the rational class index set of that vector. The map
`vector` first includes its representatives through the smaller face,
then applies the Lie map of the corrected embedding. `family` uses
`DiagramClassEnumeration.commonFamily` with those vectors. In particular
the subgroup equations, points and label counts all refer to one and
the same family. To construct `integral`, injectivity, orbit coverage
and separation are expressed for the ranges of the vector maps. This
allows `IntegralTwistFamily.of_reps` to supply the rational unipotent
factors and Jordan decompositions at precisely these points.

`average` applies `SurvivingClasses.transferred_eq_average` to this
family. The common inner index set is finite, and the outer divisor is
the number of surviving twists. Both quantities in each product still
use the original matching label. The refinement by the simply connected
cover and the descent of the factors and integrals are separate steps.
