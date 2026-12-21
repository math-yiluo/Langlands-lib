# Selecting lifts with one elliptic test fixed

Consider the [orbital products](KPFixedCentreOrbitalProducts.md) on a
finite set formed by adjoining an auxiliary place `b` to `Y`. Keep only
indices that lift outside this enlarged set. Fix a central sector expansion
with its local models, the local targets and the corresponding ordinary
components. Suppose the central character is unitary and the ordinary
component at `b` is an auxiliary discrete series.

## What the selection gives

`HasOrbitalSelection` retains the weighted product identity for all regular
power tests on `Y`, with a single test `g` on elliptic powers at `b` having
nonzero target trace. Among the indices lifting outside the enlarged set,
let `B` consist of those whose coefficient and trace on `g` are both nonzero.
Then the following conclusions hold.

* Every index in `B` has a nonzero normalized elliptic star value at `b`.
* For arbitrary finite lists of indices at all finite places, one index
  in `B` lifts at every place other than `b` where its type is on the list.
* Assuming `HasKPFiniteTypeSlices` on `B` and `Y`, one index in `B` lifts
  at every place other than `b`.

The last conclusion is conditional. The first gives a character value and
does not imply an essentially square-integrable lift at `b`.

## Proof

`HasOrbitalProducts.selection` obtains `g` from
`exists_detectingEllipticPower`. Insert it into each test tuple on `Y`.
The elliptic support gives the required witness for the orbital products.
When all target traces on `Y` are nonzero, `detect_insert` supplies an
index in `B` detected by every test of the tuple. Use `sector_elliptic_value`
at `b` and `sector_type_tests` for the remaining places. The two selection
results `HasKPTypeTests.avoid` and `HasKPTypeTests.select` now apply.
`liftsOnListedTypes_of_equiv` combines their type agreements with lifting
outside the enlarged set. In the second case the chosen index agrees
everywhere on `Y`, so the lists may all be taken to contain that index.

`HasSectorOrbitalProducts.eventually_selection` applies the result to
[products on sufficiently large sets](KPFixedCentreOrbitalArch.md).
The place `a` excluded from variation is distinct from `b`. For sufficiently
large `Z`, removing `a` and then `b` gives the free set `Y`, and adjoining
`b` recovers `Z` with `a` removed. In particular the selected indices lift
at `a`.
