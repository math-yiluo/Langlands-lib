# Maximal Jacquet modules of lifts of segment heads

`kpHeadMaximalJacquetLift_of_transfer` proves
`KPHeadMaximalJacquetLiftStatement` assuming both
`AllFieldBZ.SegmentHeadSquareIntegrableStatement` and
`KPJacquetTensorTransferStatement`. The first gives the essential square
integrability needed to apply transfer and the scalar character formulas used
in `KPHeadJacquetLinearData`. The second supplies vanishing, the character
criterion for nonvanishing, and factorwise comparison for a supplied
metaplectic tensor product. The reduction specializes these inputs to a Levi
with two positive blocks, after eliminating equalities of ranks.

## Nonvanishing

Write $R$ for the rank of the base of $\Delta$, $d$ for its length and
$\omega_\rho$ for the scalar character of the base. If the first block size
$l$ is indivisible by $R$, `zero_of_not_dvd` gives vanishing on the linear
side and transfer gives vanishing on the cover.

Otherwise `pair_factors` gives an external tensor product with an ordered
cut into lengths $d_1=l/R$ and $d_2$ adding to $d$. Transfer tests the
triviality of both factor characters on $\mu_n$. On this subgroup their
values are $\omega_\rho^{d_1}$ and $\omega_\rho^{d_2}$. The first test gives
the required power condition. For the converse, `whole_power` gives
$\omega_\rho^d=1$ there from the assumed triviality for the full linear
head. Factoring this equality and using the first test proves the second.

## Recovery of the ordered cut

A given metaplectic tensor realization is irreducible, hence nonzero.
The vanishing argument therefore forces divisibility by $R$. Apply
`pair_factors` and compare the two supplied lifts with the linear tensor
factors by transfer. For each block, `segment_eq` turns the resulting
equivalence of heads into equality of segments. Substitution now gives
`IsOrderedCut` for the supplied segments. In particular the second starts
at the original base and the first starts at its twist by the length of
the second. This argument assumes a tensor realization and does not assert
its existence.
