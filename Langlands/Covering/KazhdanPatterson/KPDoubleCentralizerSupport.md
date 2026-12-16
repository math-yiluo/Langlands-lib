# Goodness tested on the double centralizer

For a homomorphism $p:E\to G$ and $\gamma\in E$,
`KPGoodOnDoubleCentralizer p γ` tests whether $\gamma$ commutes with
every lift of every element of $G$ that commutes with the whole
centralizer of $p(\gamma)$. This test is necessary for goodness since
$p(\gamma)$ belongs to its own centralizer.

`KPTraceCoverData.good_iff_doubleCentralizer` proves sufficiency for the
rational lifts of the KP trace cover over a number field containing a
primitive $n$-th root of unity, in rank $r>1$ under
`KPMezoAssumptionOne n r c`. The test is useful for restricting the
commutators to subgroups defined by centralizers.

## Local argument

The support proof of `KPGoodPowerSupport` only needs two kinds of tests.
The first consists of scalar matrices. These give the determinant power
condition by the twisted commutator formula and the coprimality at rank
$r$. The second consists of units of the characteristic polynomial
algebra evaluated at the projected matrix. These commute with its entire
centralizer since they are polynomials in the matrix. On them the
determinant term is trivial and `KPCommutatorData.artinian_root` applies.

`KPCommutatorData.pow_of_doubleCentralizer` carries out this calculation
under the power criteria for the base pairing and field pairings. Over
a nonarchimedean local field of characteristic zero,
`kpLocalPower_of_doubleCentralizer` supplies these criteria by the
Hilbert symbol radical and the norm compatibility of the field symbols.
It handles either convention for the Hilbert symbol.

## Passage to the adeles

A local double centralizer element placed at one coordinate belongs to
the adelic double centralizer by coordinatewise commutation. Factoring
the cover element into a local lift times an element commuting with the
local cover therefore gives the same test on the local lift. Transport
to the twisted cover now gives a power at every finite place. By
`kpCharpolyPower_of_eventually_pow` the rational matrix has a root in
the characteristic polynomial algebra, so `good_of_charpolyPower`
gives goodness against all centralizing projections.
