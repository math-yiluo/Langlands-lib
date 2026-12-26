# Induction for the geometric coefficients

`coefficientInduction` proves `CoefficientInductionStatement`. This is the
well-founded recursion underlying the simultaneous orbital and elliptic
definitions in Arthur, *A stable trace formula I*, §7. Besides the
statement module, the proof uses only `coefficientRecursion`, the proof of
`CoefficientRecursionStatement`, and two support facts proved in this
file.

## Two support facts

`vanishes_away` says that a distribution on a semisimple part vanishes on
every test whose support misses the locus of that part. Writing the
distribution in the basis `D.A p` (`evaluate_block`), each basis vector is
supported over a semisimple class belonging to the part
(`DistributionBasis.supported` and `DistributionBasis.liesOver`). The
conjugacy classes of that semisimple class lie in the locus of the part, so
the basis vector vanishes on such a test.
This is the first conclusion of `LocalizationStatement`.

`proper_parts` says that, when the lower coefficients are discrete on the
auxiliary groups and each proper transfer has bounded preimages, only
finitely many semisimple parts meeting a test-bounded set carry a nonzero
proper contribution `properSum`. A nonzero proper contribution needs a
nonzero lower fibre, hence a nonzero lower coefficient whose transfer lands
in that part. For each of the finitely many representatives, bounded
preimages place such source indices in a test-bounded set of the auxiliary
group, and discreteness leaves finitely many of them. Their images give
finitely many parts. This is the second conclusion of
`ProperExpansionStatement`.

## Finiteness of the lower terms

For a test-bounded set of indices, only finitely many semisimple parts of
the residual support occur. Within each such part, the coordinate vector
has finite support. Taking their finite union gives `residual_discrete`.
The converse finiteness needed in `fibre_finite` concerns the lower terms
over one target part. If the fibre is nonempty, one of its target basis
vectors gives a nonzero distribution, so by `vanishes_away` some test
detects that part (`part_meets_test`). Boundedness of the preimages then
puts the possible source indices in test-bounded sets. Discreteness on
each source and finiteness of the representative set give a finite union.
Forgetting the target index is injective on the fibre since the source
determines its image. `residual_parts` bounds the residual parts by the
union of those for the invariant term and those given by `proper_parts`:
if the invariant coordinates and the proper contribution both vanish on a
part, so do the residual coordinates.

## The recursion

Use twice the derived dimension plus one for a non-quasi-split group,
and twice the derived dimension for a quasi-split group. Every auxiliary
step decreases this integer, including passage to a quasi-split group of
equal derived dimension (`decreases`). The recursive value in `build`
carries both the lower data and their support proofs. At each step,
`pullCoeff` takes the stable coefficient at the auxiliary index, extending
the elliptic one by zero off the admissible set. The preceding finiteness
arguments allow `assemble` to form the lower terms. `assemble_supported`
uses the elliptic support conclusion of `coefficientRecursion` on each
smaller family and the support hypotheses on the invariant terms.

Unfolding one recursive step gives the `Uses` equations (`solution`). For
uniqueness (`unique`), induct on the same rank. Agreement at all auxiliary
settings identifies both coefficient functions and the elliptic set by
these equations, hence the whole lower datum by extensionality. This
transports support to every solution. Each auxiliary setting already lies
in the indexing set, which gives closure of the resulting range
(`closure`). Applying rank induction to a predicate on the corresponding
cases gives the final induction rule.
