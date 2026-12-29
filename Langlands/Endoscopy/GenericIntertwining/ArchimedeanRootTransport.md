# Transport of classical levels along a path

`ActsOnCenter L p g` says that the matrix \(g\) intertwines the diagonal
differentials of central cocharacters \(y\) and \(p y\) for the source
Levi \(L\). A matrix supported on the permutation graph of a valid signed
permutation satisfies this condition. On each nonzero entry this follows
from `exponent_act_row`. In particular the classical Tits matrix has this
property. For a group element, multiplying the relation by the inverse
gives the formula for inverse adjoint transport.

`RootModel.rays` applies this calculation to a pair of successive compact
Weyl lifts. It assumes the root model at the source, the prescribed levels
at the next two parabolic pairs, standard Levis, a realization of the
weight path and the two actions on the respective centres. The regular
element at the second pair pulls back by \(p^{-1}\), and the one at the
third pair pulls back by \(p^{-1}q^{-1}\). The centre identity in the
weight transport ensures that each inverse image lies in the requisite
split centre. Together with the source level these are the three identities
needed by `ReadsRoots.rays` in `ArchimedeanWeightDirections`.

`RootModel.grading` packages the resulting directions as a
`RelativeGrading` for given positive integral degrees and nonzero real
trace-axis scales. Determining those numbers is separate from the sign
calculation here.
