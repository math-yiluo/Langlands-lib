# Descent of normalized weighted Lie integrals from coset comparisons

`LieSumData.UnitCosets` records data for one rational class $c$ of a
Lie sum. It specifies a compact open subgroup $K$ of the ambient group,
the largest compact subgroup $T$ of the centralizer, right $K$-invariance
of `weightedUnit`, and a compact set bounding its support on the left
quotient. The function `weight` on $G/K$ is this unit weight evaluated on
a representative. Right invariance proves the evaluation formula on any
representative (`weight_mk`). The number `count` is the complex image of
the real value of `LieSumData.weightedCount` for these subgroups.

## Comparing counts

For a second such class, `UnitCosets.Comparison` asks for translation
lattices with the same parameter group, a Frobenius lift of period dividing
$n$ on the cosets, and compatible weights. The extension weight must be
invariant, must restrict to the base weight and must take values in a given
additive subgroup $B\subseteq\mathbb C$ after the real embedding.
For $n=\ell^r$ and $\ell$ prime, `Comparison.error` proves

$$ C'-C=\ell b,\qquad b\in B,$$

where $C,C'$ are the two counts. Indeed, the compact bounds give finite
support on the translation quotients by `TranslationLattice.finite_support`.
The two applications of `LieSumData.weightedCount_eq_sum` now yield the
finite sums to which `TranslationLattice.FrobeniusLift.error` applies.
The compatibility on cosets suffices by `weight_project`.

## Including the discriminant and summing

`UnitCosets.Normalized` requires mass one on $K$ and $T$ for the respective
Haar measures, together with separation and second countability of the
ambient group. `Normalized.unitTerm_eq` applies the geometric count formula
of `WeightedCount`, giving $|D(c)|^{1/2} C$ for the normalized integral,
where $D(c)$ is the Lie discriminant of the representative.

Suppose the residue cardinality changes from $q$ to $q^{n_\ell}$ with
$n_\ell=$ `PrimeDescent.degree m ℓ`, and field elements have matching
orders. `PrimeDescent.sqrt_absoluteValue` gives descent of their square
roots of normalized absolute values. At finite order it applies
`PrimeDescent.sqrt_zpow` with exponent the negative order. At infinite
order both elements are zero.

`PrimeDescent.unitTerm` applies this result to discriminants and combines
it with the count congruence. It assumes the residue and order equalities
and the existence of normalized comparisons for all sufficiently large
primes, with one finitely generated $B$ and one translation group. It
selects the count values on this tail and uses `PrimeDescent.mul` to
recover descent of the integrals. Finally, `PrimeDescent.value` uses a
family of rational class bijections to reindex the extension sums. If
the class coefficients eventually agree at primes, the finite sum of
the descending terms times the base coefficients descends to the base
Lie sum. The coset comparisons, the matching orders and the class
bijections are hypotheses of these results.
