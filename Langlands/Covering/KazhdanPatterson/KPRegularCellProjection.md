# Tame coefficient projection on regular elementary cells

Let $I$ be the subgroup of diagonal reduction and $\widetilde I$ its
image under a local splitting. Suppose the residue characteristic $p$ is
coprime to the degree $n$. For a diagonal tuple $a$, let $t$ be the raw
$n$th power lift of its diagonal matrix.

`kpCoveredRegularCell_injOn` shows that projection is injective on
$\widetilde I t\widetilde I$. It suffices to show that if $x$ belongs to
$\widetilde I$ and $t^{-1}xt$ projects into $I$, then the conjugate itself
lies in $\widetilde I$. Indeed, this criterion applied to the ratio of two
left factors lets us compare the right factors inside the split subgroup.

To prove the criterion, remove an integral diagonal factor of $x$.
Its lift commutes with $t$ by `pow_commute_of_commute_projection`. The
remaining factor projects to the first principal congruence subgroup.
By `tendsto_residueChar_powers_of_reduction_eq_one`, its $p^j$-powers
converge to one downstairs. Continuity of the splitting gives the same
limit upstairs and conjugation preserves it. The conjugate has $n$th
power in $\widetilde I$, since all lifts of its projection have the same
$n$th power. Now `pow_mem_openSubgroup_iff_of_tendsto_coprime` gives the
claim.

`kpProjectedRegularCellTest` multiplies the anti-genuine projection of
`kpCoveredRegularCellTest` by the cardinality of the coefficient group.
For odd $n$ and strictly increasing multiplicative valuations, the
term of this sum at a star lift can contribute only for the identity
coefficient. This follows by injectivity and the power preimage calculation
in `KPRegularCellMatch`. The projected test thus agrees with the raw test
on star lifts. `kpProjectedRegularCellMatch` deduces the orbital identity
with `kpRegularCellTest`, for any coefficient character.
