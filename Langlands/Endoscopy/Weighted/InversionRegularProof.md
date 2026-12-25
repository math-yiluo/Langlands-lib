# Both regular sums for inversion equal one

`Langlands.Endoscopy.Weighted.inversionRegular` proves
[`InversionRegularStatement`](InversionRegular.md). Let \(F\) be a
nonarchimedean local field of characteristic zero with residue
characteristic greater than two. Let \(D\) be representatives of the
square classes, with unit values on the classes meeting the units, and let
\(\Delta\) be a [normalized factor](InversionSummands.md). Then the two
regular sums of `summands F D Δ` are both equal to one. The finite sums are
taken with the `Fintype` instance `classFintype`, which comes from the four
square classes.

## The endoscopic sum

The [lift space](InversionSummands.md) `lifts.inducedElliptic` has a
unique element, so `Fintype.sum_unique` reduces `endoscopicRegularSum` to
one term. Its coefficient is one by `Inversion.coefficient`. Its stable
value is `stableUnit`, the integral of the constant one against the Dirac
mass on the one-point quotient, and `stableUnit_eq` evaluates it to one.

## The transferred sum

Write \(S\) for the image of \(\mathcal O_F^\times\) in
\(F^\times/F^{\times 2}\), that is, `(unitClass F).range`. The summand of
`transferredRegularSum` at a class \(r\) is
\[
  \frac{\Delta(r)\,J(D(r))}{[Z(D(r)):1]} .
\]
By [`orbital_eq`](InversionIntegral.md) the integral \(J(D(r))\) is the
indicator \({\bf 1}_S(r)\). The connected centralizer in `summands` is the
trivial subgroup, and by [`component`](InversionClasses.md) its index in
the full centralizer, the kernel of squaring, is two. The summand is
therefore \(\Delta(r){\bf 1}_S(r)/2\).

`Finset.sum_congr_set` compares this function with the constant \(1/2\)
on \(S\). On \(S\) the factor is one by `NormalizedFactor.at_unit`, so the
summand is \(1/2\). Off \(S\) the indicator vanishes, so the summand is zero.
By [`card_support`](InversionClasses.md), \(S\) has two elements, so the sum
is \(2\cdot\tfrac12=1\).

The two computations give the equality of the sums and their common value
one. In particular neither sum depends on the choice of \(D\) or on the
values of \(\Delta\) away from \(S\).
