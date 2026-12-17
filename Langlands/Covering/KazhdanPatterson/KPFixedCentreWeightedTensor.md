# Uniform weighted trace products on regular powers

The last argument of `HasWeightedTensor` specifies pointwise matching at infinity by default. The orbital choice works by taking the same choice in tensor construction and comparison. `exists_weightedTensor` is the pointwise specialization.

`KPTraceCoverData.exists_weightedTensorOfKind` combines the local test construction of
`HasOutsideUnits.exists_powerTensorOfKind` with `exists_weightedComparisonOfKind`. The finite set
$Y$ contains all exceptions to the tame targets and the outside spherical units.
The ordinary and covered factors at infinity are fixed local tests satisfying
infinite star matching after central averaging. The assumptions include spherical
orbital transfer, rank at least two, a compatible centre, the measure pushforward,
a sector expansion with local models $\pi_{j,v}$, and fixed-centre targets $\rho_v$
for the ordinary components of the source.

The theorem chooses nonzero local multipliers $a_v,b_v$, a source coefficient
$z$ satisfying `HasKPSourceFactor`, and sector coefficients $d_j$ simultaneously.
`HasWeightedTensor` supplies a matching pair for each tuple $f$ of covered
Schwartz–Bruhat tests on $Y$ supported on regular powers, with at least one
factor supported on elliptic powers. It retains the specified factors at infinity,
the finite tail units off $Y$, and the local trace identities on $Y$.

Write $P(\pi,f)$ for the product of local character distributions on this tuple.
For each such pair admitting `HasProductCuts` with the prescribed central
measures, the ordinary compressed trace equals $P(\rho,f) z \prod_{v\in Y} a_v$.
Over the sector expansion the terms $P(\pi_j,f)d_j$, set to zero unless the
summand lifts the source outside $Y$, sum in the sense of `HasSum` to

$$P(\rho,f)\frac{(\prod_{v\in Y} a_v) z}{\prod_{v\in Y} b_v}.$$

The proof fixes the two complements by centrally averaging the tail units at
finite places and the prescribed tests at infinity. Equality of the matching
factors with these inputs passes through each central average by congruence.
This allows the same weighted comparison for every tuple. Nonvanishing of
the scalar multiplying $P(\rho,f)$ follows from $z\ne 0$ by finite products.
The theorem leaves the existence of the cuts and nonvanishing of $z$ as separate
conditions.
