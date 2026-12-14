# Character comparison on tests supported over powers

For the KP extension of $\mathrm{GL}_r(F)$ of degree $n$,
`kpGoodRegularNonpowers` is the set of good elements whose projections are
regular semisimple and have no $n$-th root in the linear group. This set
records the part of the regular locus left over after applying the character
lift identity and the vanishing of genuine characters on elements that are
not good. The construction uses the same goodness and regularity conditions
as `KPGoodRegularSupportStatement`.

## Comparison without a good support hypothesis

`IsKPCharacterLift.distribution_eq_on_power_test` applies to the positive-rank
Steinberg construction over a characteristic-zero nonarchimedean local field
with primitive roots of unity and the specified Hilbert pairing or its inverse.
Given two lifts to the same linear target with the same splitting data and
faithful coefficient character, their distribution characters agree on every
Schwartz–Bruhat test vanishing on `kpGoodRegularNonpowers`.

The proof uses the integral formulas from `kpCharacterLocalIntegrability`.
By `ae_regularSemisimple_projection` it suffices to compare the integrands on
the regular locus. Where the test vanishes both products vanish, and where
the element fails goodness both character values vanish. In the remaining
case the projection is $x^n$. The element differs from the twisted star of
$x$ by a kernel coefficient. The values of the linear target on the entire
power fibre supplied by the first lift serve for both lifts by
`IsKPCharacterLift.hasCharacterValue_star`. Translating by the kernel
coefficient multiplies both values by the same scalar. Uniqueness of local
character values proves equality. This extends the comparison argument in
`KPRankTwoLiftCharacters` to positive rank with a test condition.

## Unrestricted tests under good regular support

`kpGoodRegularNonpowers_eq_empty` **assumes** `KPGoodRegularSupportStatement`,
rank greater than one and `KPMezoAssumptionOne`. Good regular support gives
a central projection times an $n$-th power. The torus restriction of the
twisted cocycle and `cover_mem_center_iff_scalarCenterExponent` express the
central projection as a scalar with exponent
$n/\gcd(n,r-1+2rc)$. The full-rank coprimality clause makes that exponent
$n$. The scalar commutes with the linear root, so their product gives the
required root.

Under the same assumptions, `IsKPCharacterLift.nonempty_equiv_of_mezo_one`
allows equivalent linear targets. Transport one lift to the other target,
apply the test comparison on all tests, and use distribution character
separation for irreducible admissible representations. This gives an
equivalence of the covered sources without specifying their central characters.
