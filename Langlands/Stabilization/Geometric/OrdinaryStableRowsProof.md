# Proof of the stable level expansion on a semisimple part

`ordinaryStableRows` proves `OrdinaryStableRowsStatement`. The starting
point is the expansion of the stable coefficient in James Arthur,
*A stable trace formula I. General expansions*, §8, (8.7), p. 109, and
§10, Proposition 10.3(b), (10.11), p. 137. For a quasi-split group and
a fixed semisimple part $p$, we prove that for all sufficiently large
finite sets $S$ of places and every coordinate $\delta=(p,d)$,

$$
b^G(\delta) =
\operatorname{stableUnitRow}_S(\delta) +
\operatorname{properStableRow}_S(\delta).
$$

Here $b^G(\delta)$ is the orbital residual coordinate. The lower bound
on $S$ may depend on $p$ but is independent of $d$.

Apply `ordinaryLevelInduction` to the collection closed under proper
auxiliary groups. It gives the formulas on each part with the prescribed
functions $s_M^G$ and the implication of Corollary 10.4, p. 141. Apply
that implication to `Products` and `GlobalOne` at the chosen setting.
The resulting `GlobalOnePrime` includes `PartComparison` for $p$. Its
quasi-split clause gives the vanishing of the orbital residual coordinate
at every index outside the stable basis, independently of $S$.

## A single threshold

Write $L$ for the system of orbital Levis. By `discreteIndices_part`,
only finitely many coordinates $d$ on $p$ satisfy
$\delta=(p,d)\in L.\Delta^E$. For each such coordinate,
`productAdmissibility` uses product support, the restriction laws and
`DistributionBasis.weylFinite` to give eventual admissibility of every
product $\delta\ell$ in the extended elliptic domain. This bound already
works for every bounded factor $\ell$. Apply `eventually_all_finite` to
the coordinates $d$ and intersect the resulting condition with the
formula on $p$, elliptic support from `ordinaryLevels`, `GlobalOne`,
`StableFactors` and the local comparison data for the zero test.

## Restricting the unit term

For $\delta\in L.\Delta^E$, (10.11) gives `StableFormulaAt`.
Its full-group term `fullStableRow` sums over the extended bounded
classes of (8.7). In `restrict_unit` we compare its summands with those
of `stableUnitRow` by writing both sums with indicators. If the elliptic
coefficient is zero both summands vanish. Otherwise `coefficientRecursion`
puts $\delta\ell$ in the extended elliptic domain. Admissibility and
elliptic Global Theorem 1 then force this product to be stable.
`StableFactors` gives stability of $\ell$. Thus $\ell$ belongs to both
index sets and both indicators return the same summand.
Substituting the equality of sums leaves the proper Levi terms, including
their Weyl ratios, unchanged.

## Extending by zero

For $\delta\notin L.\Delta^E$ the support assertion `Covers` from
`ordinaryLevels` makes the residual coordinate zero. To prove the same
for the right side, use the test-independent inclusion `domains.fullΔ`
from the local data at the zero test. The inclusion applies because
$V$ contains both exceptional sets, so every place in $S\setminus V$
misses both. A nonzero elliptic coefficient at $\delta\ell$ would put
$\delta$ in `stablePreimage` and hence in $L.\Delta^E$. Thus every
summand of the unit term vanishes. Finally `orbitalSupport` identifies
$L.\Delta$ with the intersection of $L.\Delta^E$ and the stable basis.
The condition in `stableTerm` therefore fails for every proper Levi.
The lemma `outside` combines these two vanishings.
