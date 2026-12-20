# Descent of the standard equation from large residue fields

This module derives a sufficient criterion for the equation in
`RootInduction.LocalData.Equation` over an arbitrary residue field. It
keeps the root induction $E$, the induced diagram and the metric frame
fixed. The extension fields, their unramified quotients, local families
and regular parameters may vary with the auxiliary prime.

## Comparing a family of Lie sums

`LieSumData.PrimeFamily` gives bijections from the base rational classes
to the classes over the fields indexed by $\ell$. For all sufficiently
large primes, coefficients must match under those bijections. Each base
class comes with normalized compact subgroups and a compact support bound.
For each such class, at all sufficiently large primes the discriminant
orders must agree and a normalized comparison of cosets must exist in the
sense of `LieSumData.UnitCosets.Comparison`. The translation group and the
finitely generated subgroup containing the weights are fixed for that
class. The period bound on the coset action is
$n_\ell=\ell^{2\varphi(m)}$.

If the extension residue cardinalities equal $q^{n_\ell}$ for all large
primes, `PrimeFamily.descent` proves descent of the Lie sum. It applies
`PrimeDescent.unitTerm` separately to each class and then uses
`PrimeDescent.value` to reindex and sum. All families are indexed by the
natural numbers, so the class bijections are given on the whole index set.
The congruences and geometric comparisons only use the indicated tails.

## Stable subtraction and the local equation

`RootInduction.expansion_descent` transports the congruences through
`RootInduction.expansion`. Indeed, `PrimeDescent.stable` treats the stable
subtractions recursively. The remaining operations are multiplication by
fixed complex scalars, including the centre indices and their reciprocals,
and finite summation over the elliptic parameters. In particular the
multiplicities of parameters reaching the same row are retained.

`LocalData.equation_of_prime_descent` now compares the ordinary integral
with this expansion. If both sides descend from their extension values
and the extension equations hold at all sufficiently large primes,
`PrimeDescent.unique` gives the base equation.

`LocalData.PrimeExtensions` supplies a positive $m$, the residue cardinality
condition, and the `PrimeFamily` data both for the ordinary character and
for the trivial character at each reachable induced row.
`PrimeExtensions.equation` permits the extension equations to be given only
above an arbitrary fixed residue-size threshold. Since $q>1$ and
$n_\ell\geq\ell$, `PrimeDescent.degree_large` shows that this restriction
holds eventually. This argument is conditional on the indicated comparisons
and the equations over the larger fields. It makes no lower bound on the
base residue cardinality beyond that of a field.
