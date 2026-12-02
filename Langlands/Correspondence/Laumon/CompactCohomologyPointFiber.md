# Weil compactly supported cohomology and the condensed point fibre

`pointFiberCohomologyFinrank` is the `Module.finrank` of degree `n` cohomology
of a bounded constructible condensed complex evaluated by `pointFiberFunctor`.
The scalars of this functor are a universe lift of `PadicAlgCl ℓ`. Its base is
the spectrum of a separably closed field of positive characteristic different
from ℓ.

For a bounded constructible complex on a separated finite-type scheme over a
field of positive characteristic different from ℓ,
`finrank_pointFiberFunctor_homology` compares this number for the pullback to
a separably closed point with the dimension of the geometric stalk of the
native adic cohomology sheaf. The pullback is exact and commutes with cohomology.
By `isFiniteFree_upperStar_homology`, the pulled-back cohomology object is a
finite biproduct of copies of the condensed coefficient unit. The adic
equivalence commutes with pullback and identifies the condensed and adic units.
The two sections functors carry the unit to a one-dimensional vector space
over their respective scalar fields. Additivity then gives the same dimension
in both models.

Over a finite field `k`, `compactCohomologyDimension_fourierBase_pointFiber`
applies this comparison to `Spec k`. The geometric point associated to its
closed point is the morphism `Spec k̄ → Spec k` from the algebraic closure.
The identification uses the two projections of the geometric-fibre pullback
square and the identity structure morphism of `Spec k`. The theorem
`compactCohomologyDimension_pointFiber_lowerShriek` first pushes a complex to
`Spec k` using the condensed lower shriek. It uses
`compactCohomologyDimension_lowerShriek` to identify the resulting Weil
compact-support dimension with that of the original complex.
